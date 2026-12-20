import ForwardTPC.RemainderGap.Spine.Limit
import ForwardTPC.RemainderGap.Spine.Count
import ForwardTPC.RemainderGap.Spine.Harmonic
import ForwardTPC.RemainderGap.Spine.Joint
import ForwardTPC.RemainderGap.Spine.Cutoffs
import ForwardTPC.RemainderGap.Spine.Dyadic
import ForwardTPC.RemainderGap.Spine.Coefficient
import ForwardTPC.RemainderGap.Spine.Uniform
import ForwardTPC.RemainderGap.Spine.Comparison

/-!
# The principal target is RHRemainderGap

The equivalences and implications below do not prove the target.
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

/-- A fully rational sufficient condition. The implication from RH to
the unbounded family of successful tests is an explicit hypothesis. -/
theorem tpc_of_rh_harmonic (h : _root_.RiemannHypothesis → ExactHarmonicGap)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_exactHarmonicGap (h hrh)

theorem tpc_of_rh_jointCubeCap {a b : ℝ} (ha : 0 ≤ a) (hlt : a < twinSeries)
    (hba : b < a) (h : _root_.RiemannHypothesis → JointCubeCap a b)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_jointCubeCap ha hlt hba (h hrh)

/-- Under the old mixed comparison, neither the principal gap nor a
Möbius tail bound is required as an extra assumption. -/
theorem tpc_of_rh_mixed_cubes (cx : CX_RH_TPC_MIXED_SIEVE)
    (hu : _root_.RiemannHypothesis → UpperIntegratedPsi) (hb : FixedResidueBV)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture := by
  have hr := signedRowUpper_of_mean (meanAP_of_fixedResidueBV hb)
  have he := subquartic_of_upper (hu hrh)
  have hlt : (9/8:ℝ) < twinSeries := by linarith only [twinSeries_lower]
  exact tpc_of_jointCubeCap (by norm_num) hlt (by norm_num : (17/16:ℝ) < 9/8)
    (jointCubeCap_of_mixed cx he hr _ (by norm_num))

theorem count_of_rhGap (hg : RHRemainderGap) (ht : UpperMobiusTail)
    (hr : SignedRowUpper) (hrh : _root_.RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      c * (X:ℝ) ≤ (twinStartCount X : ℝ) * (Real.log ((X:ℝ)+2))^2 :=
  cofinal_count_of_weighted (weightedTwins_of_rhGap hg ht hr hrh)

/-- The forward chain through actual counts. The sole open RH bridge
is separate from the classical small-term estimate. -/
theorem rhToTPC_of_gap (ha : SmallMainApprox) (hg : RHRemainderGap) :
    _root_.RiemannHypothesis → AttackOnTPC.TwinPrimeConjecture :=
  fun hrh => tpc_of_cofinalCount ((rhRemainderGap_iff_count ha).mp hg hrh)

/-- Failure to tend to zero measures positive scaled twin counts along
a subsequence. It is not being inferred from ordinary infinitude. -/
theorem nonvanishing_iff_count :
    (¬ Tendsto (fun X => (rationalDefect X : ℝ)) atTop (𝓝 0)) ↔ CofinalTwinCount :=
  exactHarmonicGap_iff_not_tendsto.symm.trans exactHarmonicGap_iff_count

/-- Only the identification with the original constant uses SmallMainApprox. -/
theorem rhRemainderGap_iff_nonvanishing (ha : SmallMainApprox) :
    RHRemainderGap ↔ (_root_.RiemannHypothesis →
      ¬ Tendsto (fun X => (rationalDefect X : ℝ)) atTop (𝓝 0)) :=
  (rhRemainderGap_iff_harmonic ha).trans
    ⟨fun h hrh => exactHarmonicGap_iff_not_tendsto.mp (h hrh),
     fun h hrh => exactHarmonicGap_iff_not_tendsto.mpr (h hrh)⟩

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
#print axioms AttackOnTPC.RHTPC.refinedSmallMain_error
#print axioms AttackOnTPC.RHTPC.exactHarmonicGap_iff_weighted
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_iff_harmonic
#print axioms AttackOnTPC.RHTPC.tpc_of_exactHarmonicGap
#print axioms AttackOnTPC.RHTPC.tpc_of_rh_harmonic
#print axioms AttackOnTPC.RHTPC.twinMass_of_jointCubeCap
#print axioms AttackOnTPC.RHTPC.tpc_of_jointCubeCap
#print axioms AttackOnTPC.RHTPC.tpc_of_rh_jointCubeCap
#print axioms AttackOnTPC.RHTPC.tpc_of_rh_mixed_cubes
#print axioms AttackOnTPC.RHTPC.twinMass_le_startCount
#print axioms AttackOnTPC.RHTPC.count_cubes_of_mixed
#print axioms AttackOnTPC.RHTPC.count_of_rhGap
#print axioms AttackOnTPC.RHTPC.twinCount_le_mass_early
#print axioms AttackOnTPC.RHTPC.weightedTwins_iff_count
#print axioms AttackOnTPC.RHTPC.exactHarmonicGap_iff_count
#print axioms AttackOnTPC.RHTPC.remainderGap_iff_count
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_iff_count
#print axioms AttackOnTPC.RHTPC.tpc_of_cofinalCount
#print axioms AttackOnTPC.RHTPC.count_of_strict_margin
#print axioms AttackOnTPC.RHTPC.rhToTPC_of_gap
#print axioms AttackOnTPC.RHTPC.normalizedR_eventually_lt
#print axioms AttackOnTPC.RHTPC.remainderGap_iff_not_tendsto
#print axioms AttackOnTPC.RHTPC.exactHarmonicGap_iff_not_tendsto
#print axioms AttackOnTPC.RHTPC.rhToTPC_of_nonvanishing
#print axioms AttackOnTPC.RHTPC.nonvanishing_iff_count
#print axioms AttackOnTPC.RHTPC.rhRemainderGap_iff_nonvanishing
