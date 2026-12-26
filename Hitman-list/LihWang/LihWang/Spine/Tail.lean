import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite tail estimates for the Lih–Wang coefficient bounds.
For the linear and curvature sums the degree is k = j + 3.
For the geometric sum it is k = j + 4, after extracting the cubic. -/

namespace LihWang

private theorem finiteTail (m : ℕ) (f R : ℕ → ℝ) {D B : ℝ}
    (hzero : R 0 = B) (hpos : 0 ≤ R m)
    (hstep : ∀ j : ℕ, f j * D + R (j + 1) = R j) :
    (∑ j ∈ Finset.range m, f j) * D ≤ B := by
  have hs : ∀ n : ℕ, (∑ j ∈ Finset.range n, f j) * D + R n = B := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc, hstep n]
      exact ih
  exact (le_add_of_nonneg_right hpos).trans (hs m).le

/-- Chord tail for the full segment. -/
theorem linearTail (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) :
    (∑ j ∈ Finset.range m, ((j : ℝ) + 2) * q ^ (j + 1)) ≤
      1 / (1 - q)^2 - 1 := by
  have hd : 0 < 1 - q := sub_pos.mpr hl
  rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos hd 2), add_mul, ← le_sub_iff_add_le]
  refine finiteTail m _ (fun j => q ^ (j + 1) *
    (1 + ((j : ℝ) + 1) * (1 - q))) ?_ ?_ ?_
  · norm_num <;> ring
  · positivity
  · intro j
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Chord tail for the half segment, starting at degree four. -/
theorem geoTail (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) :
    (∑ j ∈ Finset.range m, q ^ (j + 2)) ≤ q^2 / (1 - q) := by
  rw [le_div_iff₀ (sub_pos.mpr hl)]
  refine finiteTail m _ (fun j => q ^ (j + 2)) ?_ ?_ ?_
  · rfl
  · positivity
  · intro j
    have hpow : q ^ (j + 1 + 2) = q ^ (j + 2) * q := pow_succ q (j + 2)
    rw [hpow]
    ring

/-- Curvature tail, with the two factors from differentiating twice. -/
theorem curveTail (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) :
    (∑ j ∈ Finset.range m, (((j : ℝ) + 3) * ((j : ℝ) + 2)) * q ^ (j + 1)) ≤
      2 / (1 - q)^3 - 2 := by
  have hd : 0 < 1 - q := sub_pos.mpr hl
  rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos hd 3), add_mul, ← le_sub_iff_add_le]
  refine finiteTail m _ (fun j => q ^ (j + 1) *
    (2 + 2 * ((j : ℝ) + 1) * (1 - q) +
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * (1 - q)^2)) ?_ ?_ ?_
  · norm_num <;> ring
  · positivity
  · intro j
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

end LihWang
