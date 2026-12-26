import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Adjacent midpoint inequalities control all interior secants of a finite grid. -/

namespace SteklovOdd

/-- Only indices strictly between zero and n enter the argument. Each
slope to the left of j dominates the first difference at j, which in
turn dominates each slope to the right of j. -/
theorem discrete_secant (g : ℕ → ℝ) {n : ℕ}
    (h : ∀ i : ℕ, 0 < i → i + 2 < n → g i + g (i + 2) ≤ 2 * g (i + 1))
    {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k) (hk : k < n) :
    ((j : ℝ) - i) * (g k - g j) ≤ ((k : ℝ) - j) * (g j - g i) := by
  let d (a : ℕ) := g (a + 1) - g a
  have anti (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b + 1 < n) :
      d b ≤ d a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      have hs : d (b + 1) ≤ d b := by
        change g (b + 2) - g (b + 1) ≤ g (b + 1) - g b
        linarith only [h b (ha.trans_le hab) hb]
      exact hs.trans (ih (by omega))
  have left (b : ℕ) (hib : i ≤ b) (hbj : b ≤ j) :
      ((b : ℝ) - i) * d j ≤ g b - g i := by
    induction b, hib using Nat.le_induction with
    | base => simp
    | succ b hib ih =>
      have hs : d j ≤ g (b + 1) - g b :=
        anti b j (hi.trans_le hib) (by omega) (by omega)
      have hp := ih (by omega)
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hp, hs]
  have right (b : ℕ) (hjb : j ≤ b) (hbk : b ≤ k) :
      g b - g j ≤ ((b : ℝ) - j) * d j := by
    induction b, hjb using Nat.le_induction with
    | base => simp
    | succ b hjb ih =>
      have hs : g (b + 1) - g b ≤ d j :=
        anti j b (hi.trans hij) hjb (hbk.trans_lt hk)
      have hp := ih (by omega)
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hp, hs]
  have hj : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij.le)
  have hk' : 0 ≤ (k : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hjk.le)
  calc
    _ ≤ ((j : ℝ) - i) * (((k : ℝ) - j) * d j) :=
      mul_le_mul_of_nonneg_left (right k hjk.le le_rfl) hj
    _ = ((k : ℝ) - j) * (((j : ℝ) - i) * d j) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (left j hij.le le_rfl) hk'

end SteklovOdd
