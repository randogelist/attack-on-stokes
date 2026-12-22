import URHPivot.Spine.Words
import Mathlib

/-! Rational Cauchy forms are nonnegative, including at repeated nodes. -/
set_option autoImplicit false

namespace URHConditional.Pivot

private theorem cauchy_entry (u w x p q : ℚ) (hu : 0 < u) (hw : 0 < w)
    (hx : 0 < x) :
    p * (1 / (u + w)) * q =
      2 * x * ((p / (u + x)) * (q / (w + x))) +
      (p * (u - x) / (u + x)) * (1 / (u + w)) * (q * (w - x) / (w + x)) := by
  field_simp [(add_pos hu hw).ne', (add_pos hu hx).ne', (add_pos hw hx).ne'] <;> ring

/-- Split off one square while keeping the same nodes in the residual form. -/
private theorem cauchy_split {n : ℕ} (s : Fin n → ℚ) (hs : ∀ i, 0 < s i)
    (v : Fin n → ℚ) (x : ℚ) (hx : 0 < x) :
    form (fun i j => 1 / (s i + s j)) v =
      2 * x * (∑ i, v i / (s i + x))^2 +
      form (fun i j => 1 / (s i + s j)) (fun i => v i * (s i - x) / (s i + x)) := by
  have square :
      2 * x * (∑ i, v i / (s i + x))^2 =
        ∑ i, ∑ j, 2 * x * ((v i / (s i + x)) * (v j / (s j + x))) := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [square]
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact cauchy_entry _ _ _ _ _ (hs i) (hs j) hx

private theorem cauchy_nonneg {n : ℕ} (s : Fin n → ℚ) (hs : ∀ i, 0 < s i)
    (v : Fin n → ℚ) : 0 ≤ form (fun i j => 1 / (s i + s j)) v := by
  induction n with
  | zero => simp [form]
  | succ n ih =>
    let w (i : Fin (n+1)) := v i * (s i - s 0) / (s i + s 0)
    have hw : w 0 = 0 := by simp [w]
    rw [cauchy_split s hs v (s 0) (hs 0)]
    refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hs 0).le) (sq_nonneg _)) ?_
    change 0 ≤ form (fun i j => 1 / (s i + s j)) w
    have tail := ih (fun i => s i.succ) (fun i => hs i.succ) (fun i => w i.succ)
    simpa only [form, Fin.sum_univ_succ, hw, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add] using tail

/-- The project denominator gives a nonnegative form for any list of indices. -/
theorem cauchy_psd {n : ℕ} (a : Fin n → ℕ) (v : Fin n → ℚ) :
    0 ≤ form (fun i j => 1 / (11 + (a i : ℚ) + (a j : ℚ))) v := by
  let s (i : Fin n) : ℚ := 11 / 2 + (a i : ℚ)
  have hs (i : Fin n) : 0 < s i := by dsimp only [s]; positivity
  have den (i j : Fin n) : 11 + (a i : ℚ) + (a j : ℚ) = s i + s j := by
    dsimp only [s]
    ring
  simp_rw [den]
  exact cauchy_nonneg s hs v

end URHConditional.Pivot

#print axioms URHConditional.Pivot.cauchy_psd
