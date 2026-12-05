import LanglandsAssembly.AHVRPNTFixedResponseL1
import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalErrorL1

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailArithmeticIdentity
open AHVRPNTFixedTailPrincipalCellBound
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedResponseL1

/-!
# Compact-height L1 principal remainder

Define the principal remainder algebraically from the exact one-step fixed
response identity:

  fixed increment + weighted boundary increment.

This expression is continuous because both response families are continuous.
The arithmetic increment identity identifies it with the real part of the
principal cell error when q=1 and with zero otherwise. The already proved
uniform principal-cell estimate then gives an L1 bound costing only the
compact interval length 2T.
-/

/-- Successor-indexed arithmetic remainder. Index n corresponds to the
principal cell N=n+1. -/
def principalErrorTerm
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  fixedResponse χ (n + 2) b t -
      fixedResponse χ (n + 1) b t +
    powerWeight b (n + 1) *
      (boundarySum χ (n + 2) t -
        boundarySum χ (n + 1) t)

/-- Exact identification with the principal-cell discrepancy. -/
theorem PRINCIPAL_ERROR_TERM_EQ
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) (n : ℕ) :
    principalErrorTerm χ b n t =
      if q = 1 then
        (principalCellError b t (n + 1)).re
      else 0 := by
  unfold principalErrorTerm
  rw [FIXED_RESPONSE_INCREMENT_IDENTITY
    χ b t (n + 1) (by omega)]
  ring

/-- Continuity of the algebraically defined principal remainder. -/
theorem PRINCIPAL_ERROR_TERM_CONTINUOUS
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Continuous (principalErrorTerm χ b n) := by
  unfold principalErrorTerm
  have hf2 :=
    FIXED_RESPONSE_CONTINUOUS χ (n + 2) (by omega) b hb
  have hf1 :=
    FIXED_RESPONSE_CONTINUOUS χ (n + 1) (by omega) b hb
  have hb2 :=
    BOUNDARY_SUM_CONTINUOUS χ (n + 2) (by omega)
  have hb1 :=
    BOUNDARY_SUM_CONTINUOUS χ (n + 1) (by omega)
  exact
    (hf2.sub hf1).add
      (continuous_const.mul (hb2.sub hb1))

/-- Compact-height integrability of the principal remainder. -/
def principalErrorIntegrable
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (principalErrorTerm χ b n)
      (volume.restrict (Icc (-T) T)) :=
  (PRINCIPAL_ERROR_TERM_CONTINUOUS χ b hb n).
    continuousOn.integrableOn_Icc

/-- Compact-height L1 principal remainder. -/
def principalErrorL1
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b) (n : ℕ) :
    ℝ →₁[volume.restrict (Icc (-T) T)] ℝ :=
  (principalErrorIntegrable χ T b hb n).toL1
    (principalErrorTerm χ b n)

/-- Pointwise uniform principal-remainder estimate. -/
theorem abs_principalErrorTerm_le
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (t : ℝ) :
    |principalErrorTerm χ b n t| ≤
      b * Real.rpow ((n + 1 : ℕ) : ℝ)
        (-b - (3 / 2 : ℝ)) := by
  rw [PRINCIPAL_ERROR_TERM_EQ]
  by_cases hq : q = 1
  · rw [if_pos hq]
    exact
      (Complex.abs_re_le_norm
        (principalCellError b t (n + 1))).trans
        (PRINCIPAL_CELL_ERROR_BOUND
          b hb t (n + 1) (by omega))
  · rw [if_neg hq, abs_zero]
    exact mul_nonneg hb
      (Real.rpow_nonneg (by positivity) _)

/-- L1 norm bound; the only compact-height cost is the interval length 2T. -/
theorem norm_principalErrorL1_le
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hT : 0 < T) (hb : 0 < b)
    (n : ℕ) :
    ‖principalErrorL1 χ T b hb n‖ ≤
      (2 * T) *
        (b * Real.rpow ((n + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ))) := by
  let K : ℝ :=
    b * Real.rpow ((n + 1 : ℕ) : ℝ)
      (-b - (3 / 2 : ℝ))
  have hK : 0 ≤ K :=
    mul_nonneg hb.le (Real.rpow_nonneg (by positivity) _)
  rw [principalErrorL1,
    L1.norm_of_fun_eq_integral_norm]
  have hmono :
      (∫ t,
        ‖principalErrorTerm χ b n t‖
        ∂volume.restrict (Icc (-T) T)) ≤
      ∫ _t : ℝ, K
        ∂volume.restrict (Icc (-T) T) := by
    apply integral_mono
    · exact (principalErrorIntegrable χ T b hb n).norm
    · exact integrable_const K
    · exact Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs]
        exact abs_principalErrorTerm_le
          χ b hb.le n t)
  calc
    (∫ t,
        ‖principalErrorTerm χ b n t‖
        ∂volume.restrict (Icc (-T) T))
        ≤ ∫ _t : ℝ, K
          ∂volume.restrict (Icc (-T) T) :=
      hmono
    _ = (2 * T) * K := by
      have hI : -T ≤ T := by linarith
      simp only [integral_const, MeasurableSet.univ,
        measureReal_restrict_apply, univ_inter,
        Real.volume_real_Icc_of_le hI, smul_eq_mul]
      ring
    _ = (2 * T) *
        (b * Real.rpow ((n + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ))) := rfl

end AHVRPNTFixedTailPrincipalErrorL1
end LanglandsAssembly
