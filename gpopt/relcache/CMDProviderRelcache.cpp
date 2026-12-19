//---------------------------------------------------------------------------
//	Greenplum Database
//	Copyright (C) 2011 EMC Corp.
//
//	@filename:
//		CMDProviderRelcache.cpp
//
//	@doc:
//		Implementation of a relcache-based metadata provider, which uses GPDB's
//		relcache to lookup objects given their ids.
//
//	@test:
//
//
//---------------------------------------------------------------------------

extern "C" {
#include "postgres.h"
}
#include "gpopt/mdcache/CMDAccessor.h"
#include "gpopt/gpdbwrappers.h"
#include "gpopt/relcache/CMDProviderRelcache.h"
#include "gpopt/translate/CTranslatorRelcacheToDXL.h"
#include "naucrates/dxl/CDXLUtils.h"
#include "naucrates/exception.h"

using namespace gpos;
using namespace gpdxl;
using namespace gpmd;

BOOL
CMDProviderRelcache::FDefaultCollationIsBytewise() const
{
	return gpdb::DefaultCollationIsBytewise();
}

OID
CMDProviderRelcache::GroupingComparisonDomain(OID type, OID equality) const
{
	OID equal_func = InvalidOid, hash_func = InvalidOid;
	OID domain = gpdb::GroupingComparisonDomain(type, equality, equal_func, hash_func);
	if (OidIsValid(equal_func)) m_function_dependencies.insert(equal_func);
	if (OidIsValid(hash_func)) m_function_dependencies.insert(hash_func);
	return domain;
}

// These support functions can change without appearing in the parsed SQL.
void
CMDProviderRelcache::AddPlanDependencies(PlannedStmt *stmt) const
{
	for (OID function : m_function_dependencies)
		gpdb::AddPlanFunctionDependency(stmt, function);
}

CWStringBase *
CMDProviderRelcache::GetMDObjDXLStr(CMemoryPool *mp, CMDAccessor *md_accessor,
									IMDId *md_id) const
{
	// not used
	return nullptr;
}

// return the requested metadata object
IMDCacheObject *
CMDProviderRelcache::GetMDObj(CMemoryPool *mp, CMDAccessor *md_accessor,
							  IMDId *mdid, IMDCacheObject::Emdtype mdtype) const
{
	IMDCacheObject *md_obj =
		CTranslatorRelcacheToDXL::RetrieveObject(mp, md_accessor, mdid, mdtype);
	GPOS_ASSERT(nullptr != md_obj);

	return md_obj;
}

// EOF
