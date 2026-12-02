//---------------------------------------------------------------------------
//	MONSOON DSL rule engine
//
//	@filename:
//		CDSLRuleLoader.cpp
//
//	@doc:
//		Rule-library loader. Splits a buffer into lines, parses each rule via
//		CDSLRuleParser, applies the EQ-only trust filter, and collects stats.
//		std::string / std::ifstream are confined to this file.
//---------------------------------------------------------------------------
#include "gpopt/dsl/CDSLRuleLoader.h"

#include <fstream>
#include <sstream>
#include <string>
#include <unordered_map>

#include "gpos/io/COstreamString.h"
#include "gpopt/dsl/CDSLRuleParser.h"

using namespace gpopt;

#define GPOPT_DSL_MAX_LOAD_ERRS 8

namespace
{
// Trim ASCII whitespace from both ends.
std::string
Trim(const std::string &s)
{
	size_t b = s.find_first_not_of(" \t\r\n");
	if (std::string::npos == b)
	{
		return "";
	}
	size_t e = s.find_last_not_of(" \t\r\n");
	return s.substr(b, e - b + 1);
}

std::string
CanonicalText(CMemoryPool *mp, const CDSLRule *prule)
{
	CWStringDynamic text(mp);
	COstreamString stream(&text);
	prule->OsPrint(stream);
	std::string result;
	result.reserve(text.Length());
	for (ULONG index = 0; index < text.Length(); ++index)
	{
		GPOS_ASSERT(0 <= text.GetBuffer()[index] &&
					0x7f >= text.GetBuffer()[index]);
		result.push_back((CHAR) text.GetBuffer()[index]);
	}
	return result;
}
}  // namespace

BOOL
CDSLRuleLoader::FReadSyntaxDirective(const CHAR *line, EDslSyntax requested, EDslSyntax *active)
{
	const std::string text(line);
	const std::string prefix("# syntax:");
	if (0 != text.compare(0, prefix.size(), prefix)) return true;
	const auto version = Trim(text.substr(prefix.size()));
	EDslSyntax selected;
	if ("v1" == version) selected = EDslSyntax::V1;
	else if ("v2" == version) selected = EDslSyntax::V2;
	else if ("compat" == version) selected = EDslSyntax::Compat;
	else return false;
	if (EDslSyntax::Compat != requested && selected != requested) return false;
	*active = selected;
	return true;
}

CDSLRuleArray *
CDSLRuleLoader::PdrgpdslruleLoadBuffer(CMemoryPool *mp, const CHAR *sz_content,
									   BOOL fEqOnly, SLoadStats *pstats,
									   CWStringDynamic *pstrErrs, EDslSyntax syntax)
{
	GPOS_ASSERT(nullptr != sz_content);

	CDSLRuleArray *pdrgpdslrule = GPOS_NEW(mp) CDSLRuleArray(mp);
	SLoadStats stats;
	ULONG ul_reported = 0;
	std::unordered_map<std::string, std::string> identityToCanonical;

	std::istringstream iss(sz_content);
	std::string raw;
	ULONG ul_lineno = 0;
	EDslSyntax active = syntax;
	while (std::getline(iss, raw))
	{
		ul_lineno++;
		std::string line = Trim(raw);
		if (line.empty()) continue;
		if ('#' == line[0])
		{
			if (!FReadSyntaxDirective(line.c_str(), syntax, &active))
			{
				if (nullptr != pstrErrs)
					pstrErrs->AppendFormat(GPOS_WSZ_LIT("line %d: unknown or conflicting DSL syntax version"), ul_lineno);
				if (nullptr != pstats)
				{
					stats.ul_admitted = 0;
					++stats.ul_failed;
					*pstats = stats;
				}
				pdrgpdslrule->Release();
				return nullptr;
			}
			continue;
		}

		// optional TAB-separated trailing verdict field
		std::string dsl = line;
		std::string verdict;
		size_t tab = line.find('\t');
		if (std::string::npos != tab)
		{
			dsl = Trim(line.substr(0, tab));
			verdict = Trim(line.substr(tab + 1));
		}

		// EQ-only trust filter: a present-but-non-EQ verdict is skipped; an
		// absent verdict is treated as trusted (admitted).
		if (fEqOnly && !verdict.empty() && "EQ" != verdict)
		{
			stats.ul_skipped++;
			continue;
		}

		CWStringDynamic strErr(mp);
		CDSLRule *pdslrule = CDSLRuleParser::PdslruleParse(
			mp, dsl.c_str(), verdict.empty() ? nullptr : verdict.c_str(),
			&strErr, active);
		if (nullptr == pdslrule)
		{
			stats.ul_failed++;
			if (nullptr != pstrErrs && ul_reported < GPOPT_DSL_MAX_LOAD_ERRS)
			{
				ul_reported++;
				pstrErrs->AppendFormat(GPOS_WSZ_LIT("line %d: "), ul_lineno);
				pstrErrs->Append(&strErr);
				pstrErrs->AppendCharArray("\n");
			}
			continue;
		}
		const std::string identity(pdslrule->SzIdentity());
		const std::string canonical = CanonicalText(mp, pdslrule);
		auto prior = identityToCanonical.find(identity);
		if (identityToCanonical.end() != prior && prior->second != canonical)
		{
			stats.ul_failed++;
			if (nullptr != pstrErrs && ul_reported < GPOPT_DSL_MAX_LOAD_ERRS)
			{
				++ul_reported;
				pstrErrs->AppendFormat(
					GPOS_WSZ_LIT("line %d: canonical rule identity collision ("),
					ul_lineno);
				pstrErrs->AppendCharArray(identity.c_str());
				pstrErrs->AppendCharArray(")\n");
			}
			pdslrule->Release();
			continue;
		}
		identityToCanonical.emplace(identity, canonical);
		pdslrule->SetSourceLine(ul_lineno);
		pdrgpdslrule->Append(pdslrule);
		stats.ul_admitted++;
	}

	if (nullptr != pstats)
	{
		*pstats = stats;
	}
	return pdrgpdslrule;
}

CDSLRuleArray *
CDSLRuleLoader::PdrgpdslruleLoadFile(CMemoryPool *mp, const CHAR *sz_path,
									 BOOL fEqOnly, SLoadStats *pstats,
									 CWStringDynamic *pstrErrs, EDslSyntax syntax)
{
	GPOS_ASSERT(nullptr != sz_path);

	std::ifstream ifs(sz_path);
	if (!ifs.is_open())
	{
		if (nullptr != pstrErrs)
		{
			pstrErrs->AppendCharArray("cannot open rule file: ");
			pstrErrs->AppendCharArray(sz_path);
		}
		return nullptr;
	}
	std::ostringstream oss;
	oss << ifs.rdbuf();
	std::string content = oss.str();

	return PdrgpdslruleLoadBuffer(mp, content.c_str(), fEqOnly, pstats,
								  pstrErrs, syntax);
}
