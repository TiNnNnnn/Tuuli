#include "CDSLBoolean.h"

#include "gpopt/base/CUtils.h"
#include "gpopt/operators/CScalarBooleanTest.h"
#include "gpopt/operators/CScalarBoolOp.h"

using namespace gpopt;

CExpression *
dslscalar::PexprBooleanConnective(CMemoryPool *mp, CExpression *left,
	CExpression *right, BOOL conjunction)
{
	const auto neutral = conjunction ? CUtils::FScalarConstTrue : CUtils::FScalarConstFalse;
	const auto absorbing = conjunction ? CUtils::FScalarConstFalse : CUtils::FScalarConstTrue;
	if (neutral(left))
	{
		left->Release();
		return right;
	}
	// Keep an open operand even beside an absorbing constant: it can raise an error.
	if (neutral(right) || (absorbing(left) && absorbing(right)))
	{
		right->Release();
		return left;
	}
	return GPOS_NEW(mp) CExpression(mp, GPOS_NEW(mp) CScalarBoolOp(mp,
		conjunction ? CScalarBoolOp::EboolopAnd : CScalarBoolOp::EboolopOr), left, right);
}

CExpression *
dslscalar::PexprBuildNegation(CMemoryPool *mp, CExpression *input, BOOL fNotTrue)
{
	GPOS_ASSERT(nullptr != input);
	if (fNotTrue)
	{
		return GPOS_NEW(mp) CExpression(mp,
			GPOS_NEW(mp) CScalarBooleanTest(mp, CScalarBooleanTest::EbtIsNotTrue),
			input);
	}
	// The native constructor preserves its operand, even for constants or NOT.
	return CUtils::PexprNegate(mp, input);
}
