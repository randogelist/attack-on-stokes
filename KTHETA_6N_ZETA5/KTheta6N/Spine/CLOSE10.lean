import KTheta6N.Spine.KThetaH1RadiusScalar
import KTheta6N.Spine.KThetaH1ComparisonSectionTransfer
import KTheta6N.Spine.P3Arch

/-!
Obligation 10: exact scalar cap for the frozen common witness.

This is an UNCOMPILED candidate.  The finite real-log estimate is supplied
by the candidate source theorem H1RadiusScalar.paper_scalar_upper, whose
own derivation uses the general real-log/derivative theory in mathlib and
exact rational arithmetic.  No KTheta-specific assertion is declared as an
axiom or introduced as an argument in the endpoint theorem below.

The source graph, its external Mathlib and PNT objects, and the declarations
in this file need a matching native Windows Lean 4.34.0-rc1 compilation and
theorem-level axiom audit.  This file is not evidence that either succeeded.
-/

namespace KTheta.Close10
noncomputable section

/-- Same offset and finite energy as the common ten-arcsine witness. -/
def witnessM : ℝ := H1EnergyScalarBridge.offset - 157 / 100
def witnessI : ℝ := H1ComparisonSectionTransfer.triangularComparisonEnergy

theorem witnessI_eq : witnessI = H1EnergyScalarBridge.triangularEnergy := by
  rfl

/-- Convert the source scale to the exact log certificate normalization. -/
theorem scale_eq_log_form :
    Stage3.Arch.scaleConstant = (9/8 : ℝ) + (45/16)*Real.log 2 -
      (9/8)*Real.log (3/2) := by
  have hpow : (2 : ℝ)^3 = 8 := by norm_num
  have hlog : Real.log (8 : ℝ) = 3 * Real.log (2 : ℝ) := by
    rw [← hpow, Real.log_pow] <;> norm_num
  unfold Stage3.Arch.scaleConstant
  rw [hlog]
  ring

/-- Match the nine nonzero-weight source radii without changing the witness. -/
theorem source_radius_logs :
    (fun j : Fin 9 => H1EnergyScalarBridge.lrad ⟨j.val + 1, by omega⟩) =
      H1RadiusScalar.radiusLog := by
  funext j
  unfold H1EnergyScalarBridge.lrad H1RadiusScalar.radiusLog
  rw [H1RadiusScalar.actual_radius_eq j]

/-- Stronger-than-requested endpoint with its strictly positive rational
margin. All assertions about actual frozen logarithms are proved upstream by
the candidate H1RadiusScalar source graph, rather than assumed here. -/
theorem scalar_cap_with_margin :
    (3/4 : ℝ) * witnessM - witnessI ≤
      Phase3.Arch.capEnergy - (171621964287/12500000000000000 : ℝ) := by
  have heq := H1EnergyScalarBridge.actual_scalar_of_identities
    Stage3.Arch.scaleConstant witnessI scale_eq_log_form witnessI_eq
  rw [source_radius_logs] at heq
  have hupper := H1RadiusScalar.paper_scalar_upper
  unfold Phase3.Arch.capEnergy witnessM
  linarith

/-- The exact non-strict cap used by the conditional root. -/
theorem scalar_cap :
    (3/4 : ℝ) * witnessM - witnessI ≤ Phase3.Arch.capEnergy := by
  have h := scalar_cap_with_margin
  linarith

/-- Explicit positivity of the rational gap. -/
theorem margin_positive :
    (0 : ℝ) < 171621964287/12500000000000000 := by
  norm_num

/-- The strict cap is a separate auditable consequence of the margin. -/
theorem scalar_cap_strict :
    (3/4 : ℝ) * witnessM - witnessI < Phase3.Arch.capEnergy := by
  have h := scalar_cap_with_margin
  have hp := margin_positive
  linarith

end
end KTheta.Close10
