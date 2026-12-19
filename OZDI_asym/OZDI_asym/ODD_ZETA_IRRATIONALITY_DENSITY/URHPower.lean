import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFamily
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds on the real Newton basis

Bernoulli's inequality controls a single step for exponents in [0,1].
Shifting the real argument by one then gives the negative-power estimate
at the same index, including the initial term.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem norm_basis_step {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ‖basis (x : ℂ) (k + 1)‖ =
      ‖basis (x : ℂ) k‖ * (x + (k : ℝ)) / ((k : ℝ) + 1) := by
  have hnum : ‖(x : ℂ) + (k : ℂ)‖ = x + (k : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  have hden : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
  rw [basis_succ, norm_div, norm_mul, hnum, hden]

theorem power_le_basis {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    ((k : ℝ) + 1) ^ t ≤ ‖basis ((1 + t : ℝ) : ℂ) k‖ := by
  induction k with
  | zero => simp [basis_zero]
  | succ k ih =>
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hs : -1 ≤ 1 / ((k : ℝ) + 1) :=
      le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
    have hstep : (1 + 1 / ((k : ℝ) + 1)) ^ t ≤
        (1 + t + (k : ℝ)) / ((k : ℝ) + 1) := by
      refine (rpow_one_add_le_one_add_mul_self hs ht ht').trans ?_
      apply le_of_eq
      field_simp
      ring
    have he : ((k + 1 : ℕ) : ℝ) + 1 =
        ((k : ℝ) + 1) * (1 + 1 / ((k : ℝ) + 1)) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_one_div_cancel hk.ne']
    rw [he, Real.mul_rpow hk.le (by positivity : 0 ≤ 1 + 1 / ((k : ℝ) + 1)),
      norm_basis_step (by positivity : 0 < 1 + t) k, mul_div_assoc]
    exact mul_le_mul ih hstep (by positivity) (norm_nonneg _)

theorem quarter_iff_weighted (f : ℕ → ℂ) : Quarter f ↔ Weighted f := by
  refine ⟨?_, fun h => h.quarter⟩
  intro h t ht ht'
  have hs := h (1 + t) (by linarith) (by linarith)
  refine hs.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (power_le_basis ht.le (by linarith) k) (norm_nonneg _)

/-- Shift the parameter instead of moving the finite-difference index. -/
private theorem norm_basis_shift {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ‖basis (x : ℂ) k‖ * (x + (k : ℝ)) =
      ‖basis ((1 + x : ℝ) : ℂ) k‖ * x := by
  induction k with
  | zero => simp [basis_zero]
  | succ k ih =>
    rw [norm_basis_step hx k, norm_basis_step (by positivity : 0 < 1 + x) k,
      Nat.cast_add, Nat.cast_one, ih]
    ring

theorem negative_power_le_basis {t : ℝ} (ht : -1 < t) (ht' : t < 0) (k : ℕ) :
    ((k : ℝ) + 1) ^ t ≤ ‖basis ((1 + t : ℝ) : ℂ) k‖ / (1 + t) := by
  let x := 1 + t
  have hx : 0 < x := by unfold x; linarith
  have hx' : x ≤ 1 := by unfold x; linarith
  have hk : 0 < (k : ℝ) + 1 := by positivity
  change ((k : ℝ) + 1) ^ t ≤ ‖basis (x : ℂ) k‖ / x
  apply (le_div_iff₀ hx).mpr
  calc
    _ = ((k : ℝ) + 1) ^ x * x / ((k : ℝ) + 1) := by
      have he : ((k : ℝ) + 1) ^ t = ((k : ℝ) + 1) ^ x / ((k : ℝ) + 1) := by
        simpa only [show x - 1 = t by unfold x; ring] using Real.rpow_sub_one hk.ne' x
      rw [he, div_mul_eq_mul_div]
    _ ≤ ‖basis ((1 + x : ℝ) : ℂ) k‖ * x / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (power_le_basis hx.le hx' k) hx.le) hk.le
    _ ≤ ‖basis (x : ℂ) k‖ := by
      rw [← norm_basis_shift hx k, div_le_iff₀ hk]
      exact mul_le_mul_of_nonneg_left (by linarith only [hx']) (norm_nonneg _)

theorem control_negative {f : ℕ → ℂ} (h : Control f 1) {t : ℝ}
    (ht : -1 < t) (ht' : t < 0) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ t * ‖delta f k‖) := by
  have hs := h (1 + t) (by linarith) (by linarith)
  refine (hs.hasSum.div_const (1 + t)).summable.of_nonneg_of_le
    (fun _ => by positivity) (fun k => ?_)
  rw [norm_mul, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (negative_power_le_basis ht ht' k) (norm_nonneg _)

#print axioms quarter_iff_weighted
#print axioms control_negative

end Secondgen.Admission.OddURH

end
