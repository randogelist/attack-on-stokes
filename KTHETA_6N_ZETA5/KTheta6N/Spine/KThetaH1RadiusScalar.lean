import KTheta6N.Spine.MoEnergyAmend
import KTheta6N.Spine.KThetaComparisonSemanticTransfer
import KTheta6N.Spine.KThetaH1LogEnclosures
import KTheta6N.Spine.KThetaH1EnergyScalarBridge

/-!
UNCOMPILED candidate. Transfers real logarithm enclosures to the actual nine
nonzero-weight frozen radii and the finite scalar expression. This file does
not identify that expression with the actual comparison double integral and
does not prove H1. Requires the separately uncompiled derivative-bound
candidate KThetaAtanhDerivativeBounds. No admissions or new axioms.
-/
namespace KTheta.H1RadiusScalar
noncomputable section
open KTheta.H1LogEnclosures
open KTheta.ComparisonSemanticTransfer

def radius (j : Fin 9) : ℝ := 79 * ((j.val : ℝ) + 2) / 1000
def mantissa : Fin 9 → ℝ :=
  ![24964/15625, 56169/31250, 24964/15625, 6241/5000,
    56169/31250, 305809/250000, 24964/15625, 505521/500000, 6241/5000]
def shift : Fin 9 → ℕ := ![8, 7, 6, 5, 5, 4, 4, 3, 3]
def upper : Fin 9 → ℝ :=
  ![468563/1000000, 586346/1000000, 468563/1000000, 221703/1000000,
    586346/1000000, 201500/1000000, 468563/1000000, 10982/1000000,
    221703/1000000]
def radiusLog (j : Fin 9) : ℝ := Real.log (radius j ^ 2 / 4)

/-- Match all nine entries to the actual frozen source definition. -/
theorem actual_radius_eq (j : Fin 9) :
    MoEnergyAmend.comparisonRadius ⟨j.val + 1, by omega⟩ = radius j := by
  fin_cases j <;> norm_num [MoEnergyAmend.comparisonRadius, Frontier.Arch.radii, radius]

theorem radius_range_reduction (j : Fin 9) :
    radius j ^ 2 / 4 = mantissa j / (2 : ℝ) ^ shift j := by
  fin_cases j <;> norm_num [radius, mantissa, shift]

theorem mantissa_ne_zero (j : Fin 9) : mantissa j ≠ 0 := by
  fin_cases j <;> norm_num [mantissa]

theorem mantissa_log_upper (j : Fin 9) : Real.log (mantissa j) ≤ upper j := by
  rcases frozen_mantissa_upper_bounds with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j <;> norm_num [mantissa, upper] at * <;> assumption

theorem radius_log_upper (j : Fin 9) :
    radiusLog j ≤ upper j - (shift j : ℝ) * (693134 / 1000000 : ℝ) := by
  unfold radiusLog
  rw [radius_range_reduction j]
  exact scaled_log_upper_of_mantissa (mantissa j) (upper j) (shift j)
    (mantissa_ne_zero j) (mantissa_log_upper j)

/-- Exact finite upper bound for the scalar expression, assuming only the
upstream real-log bounds. The source identity connecting this expression to
the actual comparison integral is a separate obligation. -/
theorem paper_scalar_upper :
    paperScalar (Real.log 2) (Real.log (3/2 : ℝ)) radiusLog ≤
      (-7663921621964287 / 12500000000000000 : ℝ) := by
  have h0 : radiusLog 0 ≤ upper 0 - 8*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 0
  have h1 : radiusLog 1 ≤ upper 1 - 7*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 1
  have h2 : radiusLog 2 ≤ upper 2 - 6*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 2
  have h3 : radiusLog 3 ≤ upper 3 - 5*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 3
  have h4 : radiusLog 4 ≤ upper 4 - 5*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 4
  have h5 : radiusLog 5 ≤ upper 5 - 4*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 5
  have h6 : radiusLog 6 ≤ upper 6 - 4*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 6
  have h7 : radiusLog 7 ≤ upper 7 - 3*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 7
  have h8 : radiusLog 8 ≤ upper 8 - 3*(693134 / 1000000 : ℝ) := by
    simpa [shift] using radius_log_upper 8
  have hb := paperScalar_le_intervalUpper (Real.log 2) (Real.log (3/2 : ℝ))
    (693134/1000000 : ℝ) (693148/1000000 : ℝ)
    (405464/1000000 : ℝ) radiusLog upper
    log_two_bounds.2 log_three_halves_lower h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hr : intervalUpper (693134/1000000 : ℝ) (693148/1000000 : ℝ)
      (405464/1000000 : ℝ) upper =
      (-7663921621964287 / 12500000000000000 : ℝ) := by
    simp only [intervalUpper, upper, Matrix.cons_val]
    norm_num
  rw [hr] at hb
  exact hb

theorem paper_scalar_strict_cap :
    paperScalar (Real.log 2) (Real.log (3/2 : ℝ)) radiusLog <
      -(6131/10000 : ℝ) := by
  have h := paper_scalar_upper
  linarith

/-- Once the actual comparison integral is identified with the triangular
finite energy and the source scale is identified, the certified real-log
bound gives the strict scalar cap. Both identities remain explicit. -/
theorem actual_scalar_strict_cap (scaleConst actualI : ℝ)
    (hscale : scaleConst = (9/8 : ℝ) + (45/16)*Real.log 2 -
      (9/8)*Real.log (3/2))
    (hcomparison : actualI = H1EnergyScalarBridge.triangularEnergy) :
    scaleConst + (3/4 : ℝ) * (H1EnergyScalarBridge.offset - 157/100) - actualI <
      -(6131/10000 : ℝ) := by
  have hfun :
      (fun j : Fin 9 => H1EnergyScalarBridge.lrad ⟨j.val + 1, by omega⟩) =
        radiusLog := by
    funext j
    unfold H1EnergyScalarBridge.lrad radiusLog
    rw [actual_radius_eq j]
  have h := H1EnergyScalarBridge.actual_scalar_of_identities
    scaleConst actualI hscale hcomparison
  rw [hfun] at h
  rw [h]
  exact paper_scalar_strict_cap

end
end KTheta.H1RadiusScalar
