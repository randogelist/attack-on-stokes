import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cancellation of low angular frequencies for the upper trial space. -/

namespace SteklovOdd

open MeasureTheory

private theorem angular_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (P : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, f x) = ∫ x in (0 : ℝ)..2 * Real.pi, f (x + P) := by
  rw [intervalIntegral.integral_comp_add_right f P, zero_add, add_comm (2 * Real.pi) P,
    hf.intervalIntegral_add_eq P 0, zero_add]

private theorem rotation_cancel {C S a b σ : ℝ}
    (hC : C = σ * (C * a - S * b)) (hS : S = σ * (S * a + C * b))
    (hne : σ * a ≠ 1) : C = 0 ∧ S = 0 := by
  have he : (1 - σ * a) * (C ^ 2 + S ^ 2) = 0 := by
    calc
      _ = C * (C - σ * (C * a - S * b)) + S * (S - σ * (S * a + C * b)) := by ring
      _ = 0 := by rw [← hC, ← hS, sub_self, sub_self, mul_zero, mul_zero, add_zero]
  have hz := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne.symm)
  exact ⟨sq_eq_zero_iff.mp (by linarith only [hz, sq_nonneg C, sq_nonneg S]),
    sq_eq_zero_iff.mp (by linarith only [hz, sq_nonneg C, sq_nonneg S])⟩

/-- A shift of the weight by P scales the two Fourier moments by σ and
rotates them by nP. The scalar product with the original pair forces both
moments to vanish whenever σ cos(nP) differs from one. -/
theorem weighted_trig_zero_of_shift {w : ℝ → ℝ} {P σ : ℝ} {n : ℕ}
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (ht : Function.Periodic w (2 * Real.pi)) (hp : ∀ x, w (x + P) = σ * w x)
    (hne : σ * Real.cos ((n : ℝ) * P) ≠ 1) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos ((n : ℝ) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin ((n : ℝ) * x)) = 0 := by
  let f (x : ℝ) := w x * Real.cos ((n : ℝ) * x)
  let g (x : ℝ) := w x * Real.sin ((n : ℝ) * x)
  let a := Real.cos ((n : ℝ) * P)
  let b := Real.sin ((n : ℝ) * P)
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro x
    simp only [f, ht x, mul_add, Real.cos_add_nat_mul_two_pi]
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro x
    simp only [g, ht x, mul_add, Real.sin_add_nat_mul_two_pi]
  have hc : Continuous (fun x : ℝ => (n : ℝ) * x) := continuous_const.mul continuous_id
  have hfi : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    (hi _ _).mul_continuousOn (Real.continuous_cos.comp hc).continuousOn
  have hgi : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    (hi _ _).mul_continuousOn (Real.continuous_sin.comp hc).continuousOn
  have hfc : (fun x => f (x + P)) = (fun x => σ * (f x * a - g x * b)) := by
    funext x
    simp only [f, g, a, b, hp x, mul_add, Real.cos_add]
    ring
  have hgc : (fun x => g (x + P)) = (fun x => σ * (g x * a + f x * b)) := by
    funext x
    simp only [f, g, a, b, hp x, mul_add, Real.sin_add]
    ring
  change (∫ x in (0 : ℝ)..2 * Real.pi, f x) = 0 ∧ (∫ x in (0 : ℝ)..2 * Real.pi, g x) = 0
  refine rotation_cancel (a := a) (b := b) (σ := σ) ?_ ?_ hne
  · have h := angular_shift hf P
    rw [hfc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hfi.mul_const a) (hgi.mul_const b),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at h
    exact h
  · have h := angular_shift hg P
    rw [hgc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hgi.mul_const a) (hfi.mul_const b),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at h
    exact h

theorem weighted_trig_zero {m : ℕ} {w : ℝ → ℝ} (hm : 0 < m)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hp : Function.Periodic w (2 * Real.pi / (m : ℝ)))
    {n : ℕ} (hn : 0 < n) (hnm : n < m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos ((n : ℝ) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin ((n : ℝ) * x)) = 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht := hp.nat_mul m
  rw [mul_div_cancel₀ _ hm'.ne'] at ht
  refine weighted_trig_zero_of_shift (P := 2 * Real.pi / (m : ℝ)) (σ := 1) hi ht
    (fun x => by rw [one_mul, hp x]) ?_
  have h₀ := mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) (div_pos Real.two_pi_pos hm')
  have h₁ : (n : ℝ) * (2 * Real.pi / (m : ℝ)) < 2 * Real.pi := by
    have h := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hnm : (n : ℝ) < m)
      (div_pos Real.two_pi_pos hm')
    rwa [mul_div_cancel₀ _ hm'.ne'] at h
  rw [one_mul]
  exact fun h => h₀.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
    ((neg_neg_of_pos Real.two_pi_pos).trans h₀) h₁).mp h)

/-- The zero frequency is included, since the flipped weight itself has mean zero. -/
theorem weighted_antitrig_zero {m : ℕ} {w : ℝ → ℝ} (hm : 0 < m)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hp : ∀ x, w (x + 2 * Real.pi / (m : ℝ)) = -w x) (he : Even m)
    {n : ℕ} (hnm : 2 * n < m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos ((n : ℝ) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin ((n : ℝ) * x)) = 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha : Function.Antiperiodic w (2 * Real.pi / (m : ℝ)) := hp
  have ht : Function.Periodic w (2 * Real.pi) := by
    obtain ⟨r, hr⟩ := he
    have h := ha.even_nsmul_periodic r
    rw [two_mul r, ← hr, nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne'] at h
    exact h
  refine weighted_trig_zero_of_shift (P := 2 * Real.pi / (m : ℝ)) (σ := -1) hi ht
    (fun x => by rw [neg_one_mul, hp x]) ?_
  have h₀ := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (div_pos Real.two_pi_pos hm').le
  have h₁ : (n : ℝ) * (2 * Real.pi / (m : ℝ)) < Real.pi := by
    have h := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hnm : ((2 * n : ℕ) : ℝ) < m)
      (div_pos Real.two_pi_pos hm')
    rw [mul_div_cancel₀ _ hm'.ne', Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h
    linarith only [h]
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi h₀ le_rfl h₁
  rw [Real.cos_pi] at h
  intro heq
  linarith only [h, heq]

end SteklovOdd
