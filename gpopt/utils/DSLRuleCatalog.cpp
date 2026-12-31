// Only the PostgreSQL fork with INSERT/UPDATE/DELETE RULE has this catalog.
#if __has_include("catalog/pg_orca_rule.h")
#include "gpopt/CGPOptimizer.h"
#include "gpopt/dsl/CDSLRuleEngine.h"
#include "naucrates/exception.h"

extern "C" {
#include "access/genam.h"
#include "access/htup_details.h"
#include "access/table.h"
#include "catalog/pg_orca_rule.h"
#include "commands/pg_orca_rule.h"
#include "miscadmin.h"
#include "tcop/utility.h"
#include "utils/builtins.h"
#include "utils/rel.h"
#include "utils/snapmgr.h"

void pg_orca_ensure_initialized(void);
}

// The file loader supports directives and verdicts. A catalog row is one DSL rule.
static void
CheckRuleRow(const char *rule)
{
	const char *start = rule + strspn(rule, " \f\v");
	if (!*start || *start == '#' || strpbrk(rule, "\r\n\t"))
		ereport(ERROR, (errcode(ERRCODE_INVALID_PARAMETER_VALUE),
						errmsg("pg_orca: expected one DSL rule per catalog row")));
}

static void
LoadRules(const char *text, std::string *identity = nullptr)
{
	char detail[1024] = {};
	try
	{
		if (!text) gpopt::CDSLRuleEngine::Init(getenv("MONSOON_DSL_RULES"));
		if (gpopt::CDSLRuleEngine::FLoadCatalog(text, identity, detail, sizeof(detail)))
			return;
	}
	catch (const gpos::CException &ex)
	{
		if (GPOS_MATCH_EX(ex, gpdxl::ExmaGPDB, gpdxl::ExmiGPDBError))
			PG_RE_THROW();
		snprintf(detail, sizeof(detail), "ORCA error at %s:%lu", ex.Filename(), (unsigned long) ex.Line());
	}
	catch (...)
	{
		strlcpy(detail, "Unexpected error compiling DSL rules", sizeof(detail));
	}
	ereport(ERROR, (errcode(ERRCODE_INVALID_PARAMETER_VALUE),
					errmsg("pg_orca: invalid DSL rule in pg_orca_rule"),
					errdetail_internal("%s", detail)));
}

extern "C" PGDLLEXPORT Datum
pg_orca_rule_identity(const char *rule)
{
	CheckRuleRow(rule);
	pg_orca_ensure_initialized();
	std::string identity;
	LoadRules(rule, &identity);
	return CStringGetTextDatum(identity.c_str());
}

// Keep the validation-only entry point for PostgreSQL builds without rule_hash.
extern "C" PGDLLEXPORT void
pg_orca_validate_rule(const char *rule)
{
	(void) pg_orca_rule_identity(rule);
}

#ifdef PG_ORCA_VALIDATES_RULE_WRITES
void
InstallRuleUtility(bool)
{
}
#else
// Older PostgreSQL forks only expose the utility hook after LOAD.
static ProcessUtility_hook_type previousUtility;

static void
RuleUtility(PlannedStmt *stmt, const char *query, bool readOnly,
			ProcessUtilityContext context, ParamListInfo params,
			QueryEnvironment *env, DestReceiver *dest, QueryCompletion *qc)
{
	Node *node = stmt->utilityStmt;
	const char *rule = nullptr;
	if (IsA(node, InsertRuleStmt))
		rule = castNode(InsertRuleStmt, node)->rule_text;
	else if (IsA(node, UpdateRuleStmt))
		rule = castNode(UpdateRuleStmt, node)->rule_text;
	if (rule && superuser())
		pg_orca_validate_rule(rule);
	auto next = previousUtility ? previousUtility : standard_ProcessUtility;
	next(stmt, query, readOnly, context, params, env, dest, qc);
}

void
InstallRuleUtility(bool install)
{
	if (install)
	{
		previousUtility = ProcessUtility_hook;
		ProcessUtility_hook = RuleUtility;
	}
	else
		ProcessUtility_hook = previousUtility;
}

#endif

void
SelectRuleLibrary(bool catalog)
{
	if (!catalog)
	{
		LoadRules(nullptr);
		return;
	}

	// Use the query snapshot, including earlier commands in this transaction.
	// Index order keeps library ordinals stable across heap updates.
	Relation table = table_open(OrcaRuleRelationId, AccessShareLock);
	Relation index = index_open(OrcaRuleIdIndexId, AccessShareLock);
	Snapshot snapshot = ActiveSnapshotSet() ? GetActiveSnapshot() : GetTransactionSnapshot();
	SysScanDesc scan = systable_beginscan_ordered(table, index, snapshot, 0, nullptr);
	StringInfoData buffer;
	initStringInfo(&buffer);
	HeapTuple tuple;
	while (HeapTupleIsValid(tuple = systable_getnext_ordered(scan, ForwardScanDirection)))
	{
		auto row = (Form_pg_orca_rule) GETSTRUCT(tuple);
		if (!row->is_enabled)
			continue;
		bool isnull;
		Datum value = heap_getattr(tuple, Anum_pg_orca_rule_rule_text,
								   RelationGetDescr(table), &isnull);
		if (isnull)
			elog(ERROR, "pg_orca: missing rule text");
		char *rule = TextDatumGetCString(value);
		CheckRuleRow(rule);
		appendStringInfoString(&buffer, rule);
		appendStringInfoChar(&buffer, '\n');
		pfree(rule);
	}
	systable_endscan_ordered(scan);
	index_close(index, AccessShareLock);
	table_close(table, AccessShareLock);
	LoadRules(buffer.data);
	pfree(buffer.data);
}
#endif
