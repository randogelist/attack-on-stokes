import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06AbelAnalytic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# WX-06. The remainder after the linear term in an Abel step

The first mean value estimate controls the change of the derivative
throughout a unit interval. The second applies to the function with its
linear term removed at the left endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

def stepRemainder (n : ℕ) (s : ℂ) : ℂ :=
  (decay n s - decay (n + 1) s) - s * decay n (s + 1)

private theorem neg_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : -s ≠ 0 := by
  apply neg_ne_zero.mpr
  intro he
  rw [he, Complex.zero_re] at hs
  exact lt_irrefl _ hs

private theorem decay_inside_step (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re)
    {x : ℝ} (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    ‖decay n s - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  let g : ℝ → ℂ := fun t => (-s) * (t : ℂ) ^ (-s - 1)
  have hd : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      HasDerivWithinAt f (g t) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) t := by
    intro t ht
    exact (hasDerivAt_ofReal_cpow_const (hn'.trans_le ht.1).ne'
      (neg_ne_zero_of_re_pos hs)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1),
      ‖g t‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    dsimp only [g]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hn'.trans_le ht.1),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn' ht.1 (by linarith only [hs])) (norm_nonneg _)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := g) hd hb x hx
  have hc : 0 ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by positivity
  have hl : x - (n : ℝ) ≤ 1 := by linarith only [hx.2]
  rw [norm_sub_rev]
  simpa only [f, decay, Complex.ofReal_natCast] using
    hm.trans (mul_le_of_le_one_right hc hl)

theorem norm_stepRemainder (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    ‖stepRemainder n s‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs' : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    exact add_pos hs one_pos
  let f : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (-s) + (x - (n : ℝ)) • (s * decay n (s + 1))
  let g : ℝ → ℂ := fun x =>
    (-s) * (x : ℂ) ^ (-s - 1) + s * decay n (s + 1)
  have hd : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      HasDerivWithinAt f (g x) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => (t - (n : ℝ)) • (s * decay n (s + 1)))
        (s * decay n (s + 1)) x := by
      simpa only [one_smul] using
        ((hasDerivAt_id' x).sub_const (n : ℝ)).smul_const (s * decay n (s + 1))
    have hp := hasDerivAt_ofReal_cpow_const (hn'.trans_le hx.1).ne'
      (neg_ne_zero_of_re_pos hs)
    exact (hp.add hlin).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1),
      ‖g x‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
    intro x hx
    have he : g x = s * (decay n (s + 1) - (x : ℂ) ^ (-(s + 1))) := by
      dsimp only [g]
      rw [show -s - 1 = -(s + 1) by ring]
      ring
    have hp := decay_inside_step n hn (s + 1) hs' (x := x) ⟨hx.1, hx.2.le⟩
    rw [Complex.add_re, Complex.one_re, show -(s.re + 1) - 1 = -s.re - 2 by ring] at hp
    rw [he, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := g)
    hd hb ((n : ℝ) + 1) ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩
  have he : stepRemainder n s = f (n : ℝ) - f ((n : ℝ) + 1) := by
    simp only [stepRemainder, f, sub_self, zero_smul, add_zero, add_sub_cancel_left,
      one_smul, decay, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  rw [he, norm_sub_rev]
  simpa only [add_sub_cancel_left, mul_one] using hm

theorem stepRemainder_diff (n : ℕ) (hn : 0 < n) :
    Differentiable ℂ (stepRemainder n) := by
  have shift : Differentiable ℂ (fun s : ℂ => s + 1) :=
    differentiable_id.add (differentiable_const _)
  exact ((decay_diff n hn).sub (decay_diff (n + 1) (Nat.succ_pos n))).sub
    (differentiable_id.mul ((decay_diff n hn).comp shift))

open scoped ComplexOrder in
theorem stepReal_pos (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    0 ≤ decay n x - decay (n + 1) x := by
  have he (m : ℕ) : decay m x = (((m : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [decay, Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  rw [he n, he (n + 1), ← Complex.ofReal_sub, Complex.zero_le_real]
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn)
    (Nat.cast_le.mpr (Nat.le_succ n)) (neg_nonpos.mpr hx.le))

#print axioms norm_stepRemainder
#print axioms stepRemainder_diff
#print axioms stepReal_pos

#print axioms neg_ne_zero_of_re_pos
#print axioms decay_inside_step

end Secondgen.Admission.OddURH.WX06

end
