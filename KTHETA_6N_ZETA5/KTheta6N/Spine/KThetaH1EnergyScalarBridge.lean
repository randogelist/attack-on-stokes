import KTheta6N.Spine.MoEnergyAmend
import KTheta6N.Spine.KThetaComparisonSemanticTransfer
import KTheta6N.Spine.KThetaComparisonUpperRational

/-!
Internal uncompiled candidate. This only reorganizes frozen finite sums.
No claim is made that the actual comparison integral has the stated form,
or that the logarithms are bounded by the rational certificate.
-/
open scoped BigOperators
namespace KTheta.H1EnergyScalarBridge
noncomputable section

def lrad (j : Fin 10) : ℝ :=
  Real.log (MoEnergyAmend.comparisonRadius j ^ 2 / 4)

def offset : ℝ :=
  2 * ∑ j : Fin 10, MoEnergyAmend.comparisonMass j * lrad j

def triangularEnergy : ℝ :=
  ∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
    (2 * (∑ i : Fin 10, if i < j then MoEnergyAmend.comparisonMass i else 0) +
      MoEnergyAmend.comparisonMass j) * lrad j

/-- Finite algebra connecting the frozen ten masses to the nine
nonzero coefficients in the independent rational diagnostic. -/
theorem scalar_finite_identity (L2 L32 : ℝ) :
    (9/8 : ℝ) + (45/16)*L2 - (9/8)*L32 +
      (3/4 : ℝ) * (offset - 157/100) - triangularEnergy =
    ComparisonSemanticTransfer.paperScalar L2 L32
      (fun j : Fin 9 => lrad ⟨j.val + 1, by omega⟩) := by
  simp only [offset, triangularEnergy, MoEnergyAmend.comparisonMass,
    Frontier.Arch.masses, Fin.sum_univ_succ, ComparisonSemanticTransfer.paperScalar]
  simp only [Fin.lt_def, Fin.val_succ, Fin.succ, Fin.val_mk]
  norm_num
  <;> ring

/-- The actual comparison-energy identity and actual scale identity are
explicit hypotheses. These are independent analytic and constant bridges. -/
theorem actual_scalar_of_identities (scaleConst actualI : ℝ)
    (hscale : scaleConst = (9/8 : ℝ) + (45/16)*Real.log 2 -
      (9/8)*Real.log (3/2))
    (hcomparison : actualI = triangularEnergy) :
    scaleConst + (3/4 : ℝ)*(offset - 157/100) - actualI =
    ComparisonSemanticTransfer.paperScalar (Real.log 2) (Real.log (3/2))
      (fun j : Fin 9 => lrad ⟨j.val + 1, by omega⟩) := by
  rw [hscale, hcomparison]
  exact scalar_finite_identity _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The direct rational route leaves only the exact real-log upper bound
and the identification of the actual comparison energy as hypotheses. -/
theorem cap_of_log_bound_and_energy_identity (scaleConst actualI : ℝ)
    (hscale : scaleConst = (9/8 : ℝ) + (45/16)*Real.log 2 -
      (9/8)*Real.log (3/2))
    (hcomparison : actualI = triangularEnergy)
    (hlog : ComparisonSemanticTransfer.paperScalar (Real.log 2) (Real.log (3/2))
      (fun j : Fin 9 => lrad ⟨j.val + 1, by omega⟩) ≤
      (ComparisonUpperRational.candidateUpper : ℝ)) :
    (3/4 : ℝ)*(offset - 157/100) - actualI ≤
      -(6131/10000 : ℝ) - scaleConst := by
  have heq := actual_scalar_of_identities scaleConst actualI hscale hcomparison
  have hrat : (ComparisonUpperRational.candidateUpper : ℝ) +
      (1/1000000 : ℝ) < -(6131/10000 : ℝ) := by
    norm_num [ComparisonUpperRational.candidateUpper,
      ComparisonUpperRational.atanhLower4, ComparisonUpperRational.atanhUpper4]
  linarith

end
end KTheta.H1EnergyScalarBridge
