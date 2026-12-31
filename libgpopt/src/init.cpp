//---------------------------------------------------------------------------
//	Greenplum Database
//	Copyright (C) 2011 Greenplum, Inc.
//
//	@filename:
//		init.cpp
//
//	@doc:
//		Implementation of initialization and termination functions for
//		libgpopt.
//---------------------------------------------------------------------------

#include "gpopt/init.h"

#include "gpos/_api.h"
#include "gpos/task/CWorker.h"

#include "gpopt/dsl/CDSLRuleEngine.h"
#include "gpopt/exception.h"
#include "gpopt/mdcache/CMDCache.h"
#include "gpopt/xforms/CXformFactory.h"
#include "naucrates/init.h"

#include <cstdlib>	// getenv

using namespace gpos;
using namespace gpopt;

static CMemoryPool *mp = nullptr;


void
gpopt_init_core()
{
	mp = CMemoryPoolManager::CreateMemoryPool();

	gpopt::EresExceptionInit(mp);

	CXformFactory::Init();
}

void
gpopt_init()
{
	gpopt_init_core();
	CDSLRuleEngine::Init(std::getenv("MONSOON_DSL_RULES"));
}

//---------------------------------------------------------------------------
//      @function:
//              gpopt_terminate
//
//      @doc:
//              Destroy the memory pool
//
//---------------------------------------------------------------------------
void
gpopt_terminate()
{
#ifdef GPOS_DEBUG
	CDSLRuleEngine::Shutdown();

	CMDCache::Shutdown();

	CMemoryPoolManager::Destroy(mp);

	CXformFactory::Shutdown();
#endif	// GPOS_DEBUG
}

// EOF
