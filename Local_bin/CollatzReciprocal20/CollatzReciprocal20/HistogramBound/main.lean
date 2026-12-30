import CollatzReciprocal20.HistogramBound.Spine.Joint
import CollatzReciprocal20.Spine.FromPrimitive
import CollatzReciprocal20.Spine.FixedQuota
import CollatzReciprocal20.Spine.Cover

/-! BXM (28) gives the main result. The earlier conditional routes remain available. -/
namespace CollatzRS20

theorem HistogramBound.main : HistogramBound :=
  histogram_of_bxm28 (bxm28_all 100011)

#print axioms oddCount_eq_record
#print axioms discrepancy_eq_record
#print axioms bxm28_all
#print axioms HistogramBound.main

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

theorem histogram_of_cover (h : BlockCover (300*100014 + 140)) : HistogramBound :=
  histogram_of_fixed_quota (fixed_quota_of_cover h)

theorem histogram_of_windows (h : WindowCover (300*100014 + 140)) : HistogramBound :=
  histogram_of_cover (block_cover_of_windows h)

theorem histogram_of_integer_scarcity (h : IntegerScarcity) : HistogramBound :=
  histogram_of_pair_scarcity (pair_scarcity_of_integer h)

#print axioms histogram_of_windows
#print axioms path_zero_run
#print axioms pathCarry_record
#print axioms shortCount_windows
#print axioms carry_block_budget_of_paths
#print axioms histogram_of_cover
#print axioms shortCount_eq_card
#print axioms phaseCarry_early
#print axioms carry_block_budget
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
