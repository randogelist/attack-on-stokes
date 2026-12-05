import LanglandsAssembly.AHVRPNTFixedTailBanachAbel
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailArithmeticIdentity

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel

/-!
# Exact arithmetic increment identity for the AHVRPNT fixed-tail route

For a fixed horizontal displacement b, the discrete prime-power contribution
at 1/2+b+it is exactly the critical-line contribution multiplied by
(n+1)^(-b).  For the principal character, the continuous pole subtraction is
not exactly scaled by that endpoint weight; its discrepancy is isolated as one
unit-cell error.

Thus every fixed-response increment has the exact form

  - powerWeight b N * (boundary increment at N)
  + principal cell error.

No estimate is asserted for the cell error in this module.  This is an exact
algebraic/interval-integral decomposition only.
-/

/-- Horizontal displacement from the critical line. -/
theorem point_eq_criticalPoint_add (b t : ℝ) :
    point b t = criticalPoint t + (b : ℂ) := by
  apply Complex.ext <;> simp [point, criticalPoint]

/-- The arithmetic coefficient vanishes at zero. -/
theorem twistCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistCoeff χ 0 = 0 := by
  simp [twistCoeff]

/-- One positive-index L-series term scales exactly by the real endpoint
weight when the real part is shifted horizontally. -/
theorem term_point_eq_powerWeight_mul_critical
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) (N : ℕ) :
    LSeries.term (twistCoeff χ) (point b t) (N + 1) =
      (powerWeight b N : ℂ) *
        LSeries.term (twistCoeff χ) (criticalPoint t) (N + 1) := by
  have hn : N + 1 ≠ 0 := by omega
  have hbase : ((N + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show N + 1 ≠ 0 by omega)
  rw [LSeries.term_def₀ (twistCoeff_zero χ),
    LSeries.term_def₀ (twistCoeff_zero χ),
    point_eq_criticalPoint_add]
  have hneg :
      -(criticalPoint t + (b : ℂ)) =
        -criticalPoint t + ((-b : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hneg, Complex.cpow_add _ _ hbase]
  rw [← Complex.ofReal_cpow (Nat.cast_nonneg (N + 1)) (-b)]
  simp only [powerWeight, Complex.ofReal_natCast]
  ring

/-- Adding one cutoff adds exactly one L-series term. -/
theorem primeSum_succ_sub
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (s : ℂ) :
    primeSum χ (N + 1) s - primeSum χ N s =
      LSeries.term (twistCoeff χ) s (N + 1) := by
  simp [primeSum, Finset.sum_range_succ, Nat.add_assoc]

/-- On positive adjacent intervals, the principal continuous subtraction has
the expected unit-cell increment. -/
theorem principalIntegral_succ_sub
    (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    (∫ u in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)) -
        (∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (-s)) =
      ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s) := by
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNN : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by norm_num
  have hI₁ :
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s))
        volume 1 (N : ℝ) := by
    apply intervalIntegral.intervalIntegrable_cpow
    right
    rw [Set.uIcc_of_le h1N]
    simp
  have hI₂ :
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s))
        volume (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
    apply intervalIntegral.intervalIntegrable_cpow
    right
    rw [Set.uIcc_of_le hNN]
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    simp [hN0.ne']
  have hadd := intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂
  linarith only [hadd]

/-- Exact one-step increment of the corrected prime sum. -/
def correctedIncrement {q : ℕ}
    (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) : ℂ :=
  correctedPrimeSum χ (N + 1) s - correctedPrimeSum χ N s

theorem correctedIncrement_eq_term_sub_cell
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    correctedIncrement χ N s =
      LSeries.term (twistCoeff χ) s (N + 1) -
        (if q = 1 then
          ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)
        else 0) := by
  unfold correctedIncrement correctedPrimeSum
  rw [primeSum_succ_sub]
  by_cases hq : q = 1
  · simp only [if_pos hq]
    rw [principalIntegral_succ_sub N hN s]
    ring
  · simp [hq]

/-- Principal-cell discrepancy after extracting the endpoint real-power weight. -/
def principalCellError
    (b t : ℝ) (N : ℕ) : ℂ :=
  (∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
      (u : ℂ) ^ (-(point b t))) -
    (powerWeight b N : ℂ) *
      (∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        (u : ℂ) ^ (-(criticalPoint t)))

/-- The corrected increment at displacement b is the weighted critical-line
increment plus exactly the principal cell discrepancy. -/
theorem correctedIncrement_point_eq_weighted_critical_sub_error
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    correctedIncrement χ N (point b t) =
      (powerWeight b N : ℂ) *
        correctedIncrement χ N (criticalPoint t) -
      (if q = 1 then principalCellError b t N else 0) := by
  rw [correctedIncrement_eq_term_sub_cell χ N hN (point b t),
    correctedIncrement_eq_term_sub_cell χ N hN (criticalPoint t),
    term_point_eq_powerWeight_mul_critical]
  by_cases hq : q = 1
  · simp only [if_pos hq, principalCellError]
    ring
  · simp [hq]

/-- Boundary-sum increments are the real parts of corrected critical-line
increments. -/
theorem boundarySum_succ_sub
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (t : ℝ) :
    boundarySum χ (N + 1) t - boundarySum χ N t =
      (correctedIncrement χ N (criticalPoint t)).re := by
  simp [boundarySum, correctedIncrement, Complex.sub_re]

/-- Fixed-response increments are minus the real parts of corrected increments. -/
theorem fixedResponse_succ_sub
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (b t : ℝ) :
    fixedResponse χ (N + 1) b t - fixedResponse χ N b t =
      -(correctedIncrement χ N (point b t)).re := by
  simp [fixedResponse, correctedIncrement, Complex.sub_re]
  ring

/-- Final exact receiving identity for the Banach-Abel fixed-tail route. -/
theorem FIXED_RESPONSE_INCREMENT_IDENTITY
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    fixedResponse χ (N + 1) b t - fixedResponse χ N b t =
      - powerWeight b N *
          (boundarySum χ (N + 1) t - boundarySum χ N t) +
        (if q = 1 then (principalCellError b t N).re else 0) := by
  rw [fixedResponse_succ_sub, boundarySum_succ_sub]
  rw [correctedIncrement_point_eq_weighted_critical_sub_error χ b t N hN]
  by_cases hq : q = 1
  · simp only [if_pos hq, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · simp [hq, Complex.mul_re]
    ring

end AHVRPNTFixedTailArithmeticIdentity
end LanglandsAssembly
