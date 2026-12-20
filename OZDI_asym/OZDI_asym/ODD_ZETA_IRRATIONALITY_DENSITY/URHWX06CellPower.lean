import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PowerStep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! The right-endpoint approximation for one unit cell of a complex power. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace Secondgen.Admission.OddURH.WX06

def poleCell (β : ℂ) (n : ℕ) : ℂ :=
  ∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (β - 1)

/-- Compare the integral with its endpoint using the derivative on each
subinterval ending at the right endpoint. -/
private theorem unit_cell_error (a : ℝ) (f g : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x ∈ Icc a (a + 1), HasDerivAt f (g x) x)
    (hb : ∀ x ∈ Icc a (a + 1), ‖g x‖ ≤ C) :
    ‖(∫ x in a..(a + 1), f x) - f (a + 1)‖ ≤ C := by
  have ha : a ≤ a + 1 := le_add_of_nonneg_right zero_le_one
  have hi : IntervalIntegrable f volume a (a + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc ha
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  have he : ∀ x ∈ uIoc a (a + 1), ‖f x - f (a + 1)‖ ≤ C := by
    rw [uIoc_of_le ha]
    intro x hx
    have hm := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := x) (b := a + 1) (f := f) (f' := g) (C := C)
      (fun t ht => (hd t ⟨hx.1.le.trans ht.1, ht.2⟩).hasDerivWithinAt)
      (fun t ht => hb t ⟨hx.1.le.trans ht.1, ht.2.le⟩)
      (a + 1) ⟨hx.2, le_rfl⟩
    rw [norm_sub_rev]
    exact hm.trans (mul_le_of_le_one_right hC (by linarith only [hx.1]))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := a + 1) (C := C) (f := fun x => f x - f (a + 1)) he
  rw [intervalIntegral.integral_sub hi (intervalIntegrable_const (c := f (a + 1))),
    intervalIntegral.integral_const, add_sub_cancel_left, one_smul, abs_one, mul_one] at h
  exact h

theorem poleCell_bound (β : ℂ) (hb : β.re ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ‖poleCell β n - ((n + 1 : ℕ) : ℂ) ^ (β - 1)‖ ≤
      (2 * ‖β - 1‖) / ((n : ℝ) + 1) := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (β - 1)
  let g : ℝ → ℂ := fun x => (β - 1) * (x : ℂ) ^ (β - 1 - 1)
  have hd : ∀ x ∈ Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt f (g x) x := by
    intro x hx
    by_cases hz : β - 1 = 0
    · simp only [f, g, hz, Complex.cpow_zero, zero_mul]
      exact hasDerivAt_const x (1 : ℂ)
    exact hasDerivAt_ofReal_cpow_const (hn0.trans_le hx.1).ne' hz
  have hp : (β - 1 - 1).re ≤ -1 := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith only [hb]
  have hg : ∀ x ∈ Icc (n : ℝ) ((n : ℝ) + 1), ‖g x‖ ≤ ‖β - 1‖ / (n : ℝ) := by
    intro x hx
    dsimp only [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hn0.trans_le hx.1),
      div_eq_mul_inv, ← Real.rpow_neg_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le (hn1.trans hx.1) hp).trans
      (Real.rpow_le_rpow_of_nonpos hn0 hx.1 (by norm_num))
  have h := unit_cell_error (n : ℝ) f g (div_nonneg (norm_nonneg (β - 1)) hn0.le) hd hg
  have hscale : ‖β - 1‖ / (n : ℝ) ≤ (2 * ‖β - 1‖) / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ hn0 (show 0 < (n : ℝ) + 1 by positivity)]
    exact (mul_le_mul_of_nonneg_left (show (n : ℝ) + 1 ≤ 2 * (n : ℝ) by linarith only [hn1])
      (norm_nonneg (β - 1))).trans_eq (by ring)
  simpa only [poleCell, f, Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one] using h.trans hscale

#print axioms poleCell_bound

end Secondgen.Admission.OddURH.WX06

end
