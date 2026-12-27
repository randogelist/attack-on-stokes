import LihWang.Unconditional
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite Abel summation for the prefix comparison in §44. -/


namespace LihWang.WX02

/-- Every nonempty prefix up to length `m` obeys the signed comparison. -/
def PrefixBound (m : ℕ) (a b : ℕ → ℝ) (U : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ m →
    (∑ i ∈ Finset.range l, a i) ≤ U * ∑ i ∈ Finset.range l, b i

private theorem weight_le_earlier {m : ℕ} {w : ℕ → ℝ}
    (hdec : ∀ i, i + 1 < m → w (i + 1) ≤ w i) (i j : ℕ)
    (hij : i ≤ j) (hj : j < m) : w j ≤ w i := by
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases he : i = j + 1
      · subst i
        exact le_rfl
      · exact le_trans (hdec j hj) (ih (by omega) (by omega))

/-- Peel off the final weight as a constant on the entire prefix. -/
private theorem prefix_split (m : ℕ) (a w : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m + 1), a i * w i) =
      (∑ i ∈ Finset.range m, a i * (w i - w m)) +
      (∑ i ∈ Finset.range (m + 1), a i) * w m := by
  simp only [Finset.sum_range_succ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Prefix domination extends to nonnegative decreasing weights.
No sign hypothesis on either sequence or on `U` is needed. -/
theorem prefix_weighted {m : ℕ} {a b : ℕ → ℝ} {U : ℝ}
    (h : PrefixBound m a b U) (w : ℕ → ℝ) (hw : ∀ i < m, 0 ≤ w i)
    (hdec : ∀ i, i + 1 < m → w (i + 1) ≤ w i) :
    (∑ i ∈ Finset.range m, a i * w i) ≤ U * ∑ i ∈ Finset.range m, b i * w i := by
  revert w
  revert h
  induction m with
  | zero =>
      intro h w hw hdec
      simp
  | succ m ih =>
      intro h w hw hdec
      have h' : PrefixBound m a b U := by
        intro l hl hle
        exact h l hl (by omega)
      have hrest := ih h' (fun i => w i - w m)
        (fun i hi => sub_nonneg.mpr (weight_le_earlier hdec i m hi.le (by omega)))
        (fun i hi => sub_le_sub_right (hdec i (by omega)) (w m))
      have hlast := mul_le_mul_of_nonneg_right (h (m + 1) (by omega) le_rfl)
        (hw m (by omega))
      rw [prefix_split m a w, prefix_split m b w, mul_add,
        ← mul_assoc U (∑ i ∈ Finset.range (m + 1), b i) (w m)]
      exact add_le_add hrest hlast

/-- Geometric weights, including both endpoints of the unit interval. -/
theorem prefix_pow {m : ℕ} {a b : ℕ → ℝ} {U x : ℝ}
    (h : PrefixBound m a b U) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ i ∈ Finset.range m, a i * x ^ i) ≤ U * ∑ i ∈ Finset.range m, b i * x ^ i := by
  apply prefix_weighted h (fun i => x ^ i)
  · intro i _
    exact pow_nonneg hx i
  · intro i _
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx i) hx'

end LihWang.WX02
