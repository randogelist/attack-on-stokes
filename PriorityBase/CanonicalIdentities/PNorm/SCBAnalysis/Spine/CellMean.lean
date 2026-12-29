import PNorm.SCBAnalysis.Spine.Foundation

/-!
# Arithmetic mean estimate on a finite set of height cells

BX74 with exponent one. The argument works also for an empty cell set
and does not require division by either cell sequence.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace PNorm.SCBAnalysis

private theorem ordered_cross {x y u v c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u)
    (hxy : c ≤ x * y) (huv : c ≤ u * v) :
    2 * c ≤ x * v + u * y := by
  rw [two_mul]
  rcases le_total y v with hyv | hvy
  · exact add_le_add (hxy.trans (mul_le_mul_of_nonneg_left hyv hx))
      (hxy.trans (mul_le_mul_of_nonneg_right hxu hy))
  · calc
      c + c ≤ x * y + u * v := add_le_add hxy huv
      _ ≤ x * v + u * y := by
        apply sub_nonneg.mp
        rw [show x * v + u * y - (x * y + u * v) = (u - x) * (y - v) by ring]
        exact mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hvy)

/-- Summing the crossed estimate over all ordered pairs counts the
uniform cell lower bound once per pair after cancellation of two. -/
theorem cell_mean (s : Finset ℕ) (A b : ℕ → ℝ) (c : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ A i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, c ≤ A i * b i) :
    c * (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, A i) * ∑ i ∈ s, b i := by
  have pair (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      2 * c ≤ A i * b j + A j * b i := by
    rcases le_total (A i) (A j) with hij | hji
    · exact ordered_cross (ha i hi) (hb i hi) hij (h i hi) (h j hj)
    · rw [add_comm]
      exact ordered_cross (ha j hj) (hb j hj) hji (h j hj) (h i hi)
  have row (i : ℕ) (hi : i ∈ s) :
      (s.card : ℝ) * (2 * c) ≤
        A i * (∑ j ∈ s, b j) + (∑ j ∈ s, A j) * b i := by
    calc
      _ = ∑ _j ∈ s, (2 * c) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, (A i * b j + A j * b i) := Finset.sum_le_sum (pair i hi)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  suffices hh : 2 * (c * (s.card : ℝ) ^ 2) ≤
      2 * ((∑ i ∈ s, A i) * (∑ i ∈ s, b i)) by
    linarith only [hh]
  calc
    _ = (s.card : ℝ) * ((s.card : ℝ) * (2 * c)) := by ring
    _ = ∑ _i ∈ s, ((s.card : ℝ) * (2 * c)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (A i * (∑ j ∈ s, b j) + (∑ j ∈ s, A j) * b i) :=
      Finset.sum_le_sum row
    _ = (∑ i ∈ s, A i) * (∑ j ∈ s, b j) + (∑ j ∈ s, A j) * (∑ i ∈ s, b i) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [two_mul]

end PNorm.SCBAnalysis

end
