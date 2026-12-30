import CollatzReciprocal20.Spine.FromPrimitive
import CollatzReciprocal20.Spine.FixedQuota
import CollatzReciprocal20.Spine.Sparse

/-! Focused work check. The fixed quota estimate is still an input. -/
namespace CollatzRS20

theorem histogram_of_primitive (h : PrimitiveBound 100014) : HistogramBound :=
  histogram_of_bxm28 (bxm28_of_primitive 100011 h)

theorem histogram_of_reduced (h : ReducedStep 100014) : HistogramBound :=
  histogram_of_bxm28 (bxm28_of_reduced 100011 h)

theorem histogram_of_block (h : BlockContraction 100014) : HistogramBound :=
  histogram_of_reduced (reduced_of_block h)

theorem histogram_of_pair_scarcity (h : PairScarcity) : HistogramBound :=
  histogram_of_block (block_of_scarcity 100014 h)

theorem histogram_of_fixed_quota (h : FixedQuota 100014) : HistogramBound :=
  histogram_of_block (block_of_fixed_quota h)

theorem histogram_of_integer_scarcity (h : IntegerScarcity) : HistogramBound :=
  histogram_of_pair_scarcity (pair_scarcity_of_integer h)

#print axioms early_probability
#print axioms sparse_block_bound
#print axioms shortCount_one
#print axioms first_contraction
#print axioms histogram_of_fixed_quota
#print axioms histogram_of_pair_scarcity
#print axioms offsetVariation_eq
#print axioms prefixFiber_joint
#print axioms bxm28_of_primitive
#print axioms histogram_of_reduced

end CollatzRS20
