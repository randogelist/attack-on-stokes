import ZETA7_GDMRH_CONDITIONAL.Spine.FullDiskComparison

/-!
LEANX root for the exact paper-closed GDMRHCP target.
No new research axiom or additional comparison premise.
This source is prepared for future authorized native verification;
no Lean invocation is performed by its publication.
-/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped Topology

namespace Zeta7GDMRH
open LanglandsAssembly.AHVRPNTSharpCutoff

/-- The literal FULL_AHVR hypothesis supplies the comparison provider
of the already verified GDMRH receiver, including all three fields
on its exact original domain. -/
theorem GDMRHCP_of_fullAHVR
    (hA : AHVR.ArithmeticHilbertVectorResolvent) :
    GDMRHComparisonProviderSeven := by
  intro L D
  letI : NeZero L := ⟨by have := D.modulus_ge_two; omega⟩
  let A := D.approximants
  have hc (j : ℕ) : L.Coprime (A.q j) :=
    ((A.prime j).coprime_iff_not_dvd.mpr
      (A.coprime_modulus D.modulus_ge_two j)).symm
  let H : ℕ → ℂ → ℂ := fun j =>
    letI : NeZero (A.q j) := ⟨(A.prime j).ne_zero⟩
    cpH L (A.q j) (A.numerator j)
  obtain ⟨C, hC, hGamma⟩ := cpWeightedGamma_uniform_disk L
  refine ⟨{
    H := H
    holomorphic := ?_
    exactAgreement := ?_
    correctionBound := ?_
  }⟩
  · intro j s hs
    letI : NeZero (A.q j) := ⟨(A.prime j).ne_zero⟩
    letI : Fact (A.q j).Prime := ⟨A.prime j⟩
    exact (cpH_differentiableOn hA (hc j) (A.numerator j)).differentiableAt
      (rightDomain_open.mem_nhds (cpDisk_subset_rightDomain hs))
  · intro j σ hσ
    letI : NeZero (A.q j) := ⟨(A.prime j).ne_zero⟩
    letI : Fact (A.q j).Prime := ⟨A.prime j⟩
    have hres : A.residue j =
        kingsGaussCoefficient (A.numerator j : ZMod (A.q j)) 1 := by
      rw [kingsGaussCoefficient_one] <;> rfl
    change cpH L (A.q j) (A.numerator j) (σ : ℂ) =
      rationalPhasePrimeSeries 3 L (A.phase j) σ -
        A.residue j / ((σ : ℂ) - 1)
    rw [cpH_eq_centered_prime hA (hc j) (A.numerator j)
      (σ : ℂ) (by simpa using hσ), cpPrimeSeries_eq_rational, hres] <;> rfl
  · refine ⟨cpFullBound L C, cpFullBound_nonneg L C hC, ?_⟩
    intro j s hs
    letI : NeZero (A.q j) := ⟨(A.prime j).ne_zero⟩
    letI : Fact (A.q j).Prime := ⟨A.prime j⟩
    have hs' : s ∈ cpDisk := ball_subset_closedBall hs
    have hR : cpResolvent (L := L) (A.numerator j : ZMod (A.q j)) s =
        D.R j s := cpResolvent_eq_directionalResolvent A D.modulus_ge_two j s
    change ‖cpH L (A.q j) (A.numerator j) s + D.R j s‖ ≤ _
    rw [← hR]
    exact cpH_add_resolvent_norm_le (hc j) (A.numerator j) s hs' C
      (hGamma (hc j) (A.numerator j : ZMod (A.q j)) s hs')

#check AHVR.ArithmeticHilbertVectorResolvent
#check AHVR.CharacterWitness
#check completion_nonzero_of_fullAHVR
#print axioms completion_nonzero_of_fullAHVR
#check actualMultiplicityPoisson_of_fullAHVR
#print axioms actualMultiplicityPoisson_of_fullAHVR
#check completedResponse_centered_of_fullAHVR
#print axioms completedResponse_centered_of_fullAHVR
#check conductor_product_of_coprime
#print axioms conductor_product_of_coprime
#check primitiveGaussAggregate_eq
#print axioms primitiveGaussAggregate_eq
#check cpPrimitiveSeries_eq_characterSum
#print axioms cpPrimitiveSeries_eq_characterSum
#check primitiveEulerResponse_eq_negMangoldt
#print axioms primitiveEulerResponse_eq_negMangoldt
#check cpWeightedGamma_uniform_disk
#print axioms cpWeightedGamma_uniform_disk
#check cpNonprimeWeight_summable
#print axioms cpNonprimeWeight_summable
#check cpCorrection_differentiableOn
#print axioms cpCorrection_differentiableOn
#check cpCorrection_norm_le
#print axioms cpCorrection_norm_le
#check cpCharacterZeroSum_hasSum
#print axioms cpCharacterZeroSum_hasSum
#check cpResolvent_eq_directionalResolvent
#print axioms cpResolvent_eq_directionalResolvent
#check cpResolvent_euler
#print axioms cpResolvent_euler
#check cpH_eq_centered_prime
#print axioms cpH_eq_centered_prime
#check cpH_add_resolvent_norm_le
#print axioms cpH_add_resolvent_norm_le
#check GDMRHCP_of_fullAHVR
#print axioms GDMRHCP_of_fullAHVR

end Zeta7GDMRH
