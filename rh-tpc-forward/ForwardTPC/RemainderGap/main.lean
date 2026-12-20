import ForwardTPC.RemainderGap.Spine.Cutoffs
import ForwardTPC.RemainderGap.Spine.Dyadic
import ForwardTPC.RemainderGap.Spine.Coefficient
import ForwardTPC.RemainderGap.Spine.Uniform
import ForwardTPC.RemainderGap.Spine.Comparison

/-!
# The principal target is RHRemainderGap

Pre-Lean. The equivalences and implications below do not prove the target.
The main route is independent of the legacy mixed comparison.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- Restricting to powers of two uses the full small-divisor approximation.
The unrestricted and sparse rational tests need no such premise. -/
theorem rhRemainderGap_iff_dyadic (ha : SmallMainApprox) :
    RHRemainderGap ↔ (_root_.RiemannHypothesis → DyadicRemainderSaving) :=
  ⟨fun h hrh => (dyadic_iff_gap ha).mpr (h hrh),
   fun h hrh => (dyadic_iff_gap ha).mp (h hrh)⟩

theorem weightedTwins_of_rhGap (hg : RHRemainderGap) (ht : UpperMobiusTail)
    (hr : SignedRowUpper) (hrh : _root_.RiemannHypothesis) : CofinalWeightedTwins :=
  smallExcess_iff_weightedTwins.mp (smallExcess_of_one_sided ht hr (hg hrh))

/-- The gap and one-sided analytic inputs give the ordinary twin-prime statement. -/
theorem tpc_of_rhGap_one_sided (hg : RHRemainderGap) (ht : UpperMobiusTail)
    (hr : SignedRowUpper) (hrh : _root_.RiemannHypothesis) :
    AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_cofinal (weightedTwins_of_rhGap hg ht hr hrh)

/-- This version requires no specified limit for the coefficient. -/
theorem tpc_of_rhGap_convergence_bv (hg : RHRemainderGap)
    {L : ℝ} (hc : Tendsto mainCoeff atTop (𝓝 L)) (hb : FixedResidueBV)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_rhGap_one_sided hg (upperMobiusTail_of_convergence hc)
    (signedRowUpper_of_mean (meanAP_of_fixedResidueBV hb)) hrh

theorem tpc_of_rh_sparse (hs : _root_.RiemannHypothesis → SparseRemainderSaving)
    (ht : UpperMobiusTail) (hb : FixedResidueBV) (hrh : _root_.RiemannHypothesis) :
    AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_rhGap_one_sided (rhRemainderGap_iff_sparse.mpr hs) ht
    (signedRowUpper_of_mean (meanAP_of_fixedResidueBV hb)) hrh

end AttackOnTPC.RHTPC
end

#print axioms AttackOnTPC.RHTPC.twinSeries_limit
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_iff
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_iff_rational
#print axioms AttackOnTPC.RHTPC.no_stop_step
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_iff_sparse
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_iff_dyadic
#print axioms AttackOnTPC.RHTPC.remainderGap_iff_weightedTwins
#print axioms AttackOnTPC.RHTPC.gap_slope
#print axioms AttackOnTPC.RHTPC.cofinal_coeff_above
#print axioms AttackOnTPC.RHTPC.coeff_lower_of_tail
#print axioms AttackOnTPC.RHTPC.fixedResidueBV_of_uniformOddRows
#print axioms AttackOnTPC.RHTPC.meanAP_of_fixedResidueBV
#print axioms AttackOnTPC.RHTPC.remainderGap_of_joint_quarter
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_of_mixed
#print axioms AttackOnTPC.RHTPC.weightedTwins_of_rhGap
#print axioms AttackOnTPC.RHTPC.tpc_of_rhGap_one_sided
#print axioms AttackOnTPC.RHTPC.tpc_of_rhGap_convergence_bv
#print axioms AttackOnTPC.RHTPC.tpc_of_rh_sparse
