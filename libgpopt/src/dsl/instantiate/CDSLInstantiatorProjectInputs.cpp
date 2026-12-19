// Source aliases and captured shells keep their original output identities.
#include "gpopt/dsl/CDSLInstantiator.h"

#include "CDSLInstantiatorUtils.h"
#include "gpos/common/CAutoRef.h"
#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CLogicalGbAgg.h"
#include "gpopt/operators/CLogicalProject.h"
#include "gpopt/operators/CScalarProjectList.h"

using namespace gpopt;
using namespace gpopt::dslinstantiator;

namespace
{
// A source column must denote one target throughout the scalar program.
BOOL
FMapInputs(CMemoryPool *mp, const CColRefArray *source, const CColRefArray *target,
           UlongToColRefMap *mapping)
{
	if (!source || !target || source->Size() != target->Size()) return false;
	for (ULONG i = 0; i < source->Size(); ++i)
	{
		CColRef *from = (*source)[i];
		CColRef *to = (*target)[i];
		if (!FSameColumnType(from, to)) return false;
		const ULONG id = from->Id();
		if (auto *previous = mapping->Find(&id))
		{
			if (previous != to) return false;
		}
		else
			mapping->InsertUnique(GPOS_NEW(mp) ULONG(id), to);
	}
	return true;
}

// Remap only inputs. Project elements are the stable interface to the parent.
CExpression *
PexprRemapProjectListInputs(CMemoryPool *mp, CExpression *list, UlongToColRefMap *mapping)
{
	if (COperator::EopScalarProjectList != list->Pop()->Eopid()) return nullptr;
	CAutoRef<CExpressionArray> items(GPOS_NEW(mp) CExpressionArray(mp));
	for (ULONG i = 0; i < list->Arity(); ++i)
	{
		auto *item = (*list)[i];
		if (item->Arity() != 1 || COperator::EopScalarProjectElement != item->Pop()->Eopid())
			return nullptr;
		CExpression *value = PexprRemapPredicate(mp, (*item)[0], mapping);
		item->Pop()->AddRef();
		items->Append(GPOS_NEW(mp) CExpression(mp, item->Pop(), value));
	}
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items.Reset());
}

// Recreate a missing grouping identity below the aggregate. The parent still
// expects the source key even when the rebuilt input uses a different column.
CExpression *
PexprEnsureAggGroupingColumns(CMemoryPool *mp, CExpression *child,
                              const CColRefArray *keys, UlongToColRefMap *mapping)
{
	const auto *outputs = child->DeriveOutputColumns();
	CAutoRef<CExpressionArray> items(GPOS_NEW(mp) CExpressionArray(mp));
	for (ULONG i = 0; i < keys->Size(); ++i)
	{
		CColRef *key = (*keys)[i];
		if (outputs->FMember(key)) continue;
		const ULONG id = key->Id();
		CColRef *input = mapping->Find(&id);
		if (!input || !outputs->FMember(input) || !FSameColumnType(key, input))
			return nullptr;
		items->Append(CUtils::PexprScalarProjectElement(mp, key, CUtils::PexprScalarIdent(mp, input)));
	}
	child->AddRef();
	if (!items->Size()) return child;
	auto *list = GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarProjectList(mp), items.Reset());
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CLogicalProject(mp), child, list);
}

CExpression *
PexprRestoreProjectAggShell(CMemoryPool *mp, CExpression *shell,
                            CExpression *child, UlongToColRefMap *mapping)
{
	const auto id = shell->Pop()->Eopid();
	GPOS_ASSERT(COperator::EopLogicalProject == id || COperator::EopLogicalGbAgg == id);
	GPOS_ASSERT(2 == shell->Arity());

	CAutoRef<CExpression> restored;
	if (COperator::EopLogicalGbAgg == (*shell)[0]->Pop()->Eopid())
	{
		restored = PexprRestoreProjectAggShell(mp, (*shell)[0], child, mapping);
		if (!restored.Value()) return nullptr;
		child = restored.Value();
	}
	CAutoRef<CExpression> input;
	if (COperator::EopLogicalGbAgg == id)
	{
		auto *keys = CLogicalGbAgg::PopConvert(shell->Pop())->Pdrgpcr();
		input = PexprEnsureAggGroupingColumns(mp, child, keys, mapping);
		if (!input.Value()) return nullptr;
	}
	else
	{
		child->AddRef();
		input = child;
	}

	// The aggregate restores the original names. Its parent may already refer to them.
	CExpression *list = (*shell)[1];
	const auto *outputs = input->DeriveOutputColumns();
	if (COperator::EopLogicalProject == id && outputs->ContainsAll(list->DeriveUsedColumns()))
		list->AddRef();
	else
		list = PexprRemapProjectListInputs(mp, list, mapping);
	if (!list || !outputs->ContainsAll(list->DeriveUsedColumns()))
	{
		CRefCount::SafeRelease(list);
		return nullptr;
	}
	shell->Pop()->AddRef();
	return GPOS_NEW(mp) CExpression(mp, shell->Pop(), input.Reset(), list);
}
}  // namespace

// Borrow the columns and captured list. Consume the child on every path.
CExpression *
gpopt::dslinstantiator::PexprRebindProject(CMemoryPool *mp, CExpression *child,
	const CColRefArray *source, const CColRefArray *target, CExpression *list)
{
	CAutoRef<CExpression> input(child);
	if (!source || !target || !list) return nullptr;
	if (CColRef::Equals(source, target))
		list->AddRef();
	else
	{
		CAutoRef<UlongToColRefMap> mapping(GPOS_NEW(mp) UlongToColRefMap(mp));
		if (!FMapInputs(mp, source, target, mapping.Value())) return nullptr;
		list = PexprRemapProjectListInputs(mp, list, mapping.Value());
	}
	if (!list || !child->DeriveOutputColumns()->ContainsAll(list->DeriveUsedColumns()))
	{
		CRefCount::SafeRelease(list);
		return nullptr;
	}
	return PexprProjectWithoutSelfAliases(mp, input.Reset(), list);
}

CExpression *
gpopt::dslinstantiator::PexprRestoreProject(CMemoryPool *mp, CExpression *shell,
	CExpression *child, const CColRefArray *source, const CColRefArray *target)
{
	CAutoRef<UlongToColRefMap> mapping(GPOS_NEW(mp) UlongToColRefMap(mp));
	if (!FMapInputs(mp, source, target, mapping.Value()) ||
		!FColSetContainsArray(child->DeriveOutputColumns(), target))
		return nullptr;
	return PexprRestoreProjectAggShell(mp, shell, child, mapping.Value());
}
