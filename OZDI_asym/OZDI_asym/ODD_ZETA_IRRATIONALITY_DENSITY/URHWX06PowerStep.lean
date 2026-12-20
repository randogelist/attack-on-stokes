import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Mellin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Complex Dirichlet weights and a sharp bound for their first differences. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

def decay (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-s)

theorem decay_diff (n : ℕ) (hn : 0 < n) : Differentiable ℂ (decay n) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
  exact hneg.const_cpow (Or.inl hn')

theorem norm_decay (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ‖decay n s‖ = (n : ℝ) ^ (-s.re) := by
  rw [decay, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]

theorem div_eq_mul_decay (a : ℂ) (n : ℕ) (s : ℂ) :
    a / (n : ℂ) ^ s = a * decay n s := by
  rw [decay, Complex.cpow_neg, div_eq_mul_inv]

/-- On the real interval from n to n+1 the derivative has norm
‖s‖ x^(-Re(s)-1), maximized at the left endpoint. -/
theorem norm_decay_step (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    ‖decay n s - decay (n+1) s‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs0 : -s ≠ 0 := by
    apply neg_ne_zero.mpr
    intro he
    rw [he, Complex.zero_re] at hs
    exact (lt_irrefl _ hs)
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  let g : ℝ → ℂ := fun x => (-s) * (x : ℂ) ^ (-s - 1)
  have hd : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      HasDerivWithinAt f (g x) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (hn'.trans_le hx.1).ne' hs0).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1),
      ‖g x‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := hn'.trans_le hx.1
    have he : -s.re - 1 ≤ 0 := sub_nonpos.mpr ((neg_nonpos.mpr hs.le).trans zero_le_one)
    dsimp only [g]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn' hx.1 he) (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := g)
    hd hb ((n : ℝ) + 1) ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩
  rw [norm_sub_rev]
  simpa only [f, decay, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast, add_sub_cancel_left, mul_one] using h

#print axioms decay_diff
#print axioms norm_decay
#print axioms div_eq_mul_decay
#print axioms norm_decay_step

end Secondgen.Admission.OddURH.WX06

end
