import LanglandsAssembly.AHVRPNTMovingAbelNumerics

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBanachAbel

/-!
# Quantitative Banach-space Abel bound for the fixed-tail route

The fixed-abscissa tail problem is naturally an L¹-valued Dirichlet-test
problem.  This module proves the quantitative finite Abel estimate abstractly
in any real normed vector space.

If A_n is a bounded sequence of partial sums and f_n is nonnegative and
antitone, then a weighted block of increments A_{n+1}-A_n is bounded by twice
the partial-sum bound times the first weight.

This is theorem-only functional analysis.  It does not identify the actual
AHVRPNT boundary sums with the fixed-response increments; that arithmetic
identification remains the next FixedTail obligation.
-/

open Finset

/-- Quantitative finite Dirichlet bound from bounded partial sums. -/
theorem norm_weighted_range_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ) (z : ℕ → E) (B : ℝ)
    (hf0 : ∀ n, 0 ≤ f n)
    (hanti : Antitone f)
    (hB : ∀ n, ‖∑ i ∈ range n, z i‖ ≤ B)
    (n : ℕ) :
    ‖∑ i ∈ range n, f i • z i‖ ≤ B * f 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  have hB0 : 0 ≤ B := by
    have h := hB 0
    simpa using h
  rw [sum_range_by_parts f z n]
  have hlast :
      ‖f (n - 1) • ∑ i ∈ range n, z i‖ ≤ B * f (n - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    calc
      f (n - 1) * ‖∑ i ∈ range n, z i‖ ≤ f (n - 1) * B :=
        mul_le_mul_of_nonneg_left (hB n) (hf0 _)
      _ = B * f (n - 1) := by ring
  have htel :
      (∑ i ∈ range (n - 1), (f i - f (i + 1))) =
        f 0 - f (n - 1) := by
    calc
      (∑ i ∈ range (n - 1), (f i - f (i + 1))) =
          -(∑ i ∈ range (n - 1), (f (i + 1) - f i)) := by
            rw [← sum_neg_distrib]
            apply sum_congr rfl
            intro i hi
            ring
      _ = -(f (n - 1) - f 0) := by
            rw [sum_range_sub f (n - 1)]
      _ = f 0 - f (n - 1) := by ring
  have hsum :
      ‖∑ i ∈ range (n - 1),
          (f (i + 1) - f i) • (∑ j ∈ range (i + 1), z j)‖ ≤
        B * (f 0 - f (n - 1)) := by
    calc
      _ ≤ ∑ i ∈ range (n - 1),
          ‖(f (i + 1) - f i) • (∑ j ∈ range (i + 1), z j)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i ∈ range (n - 1),
          (f i - f (i + 1)) * B := by
            apply sum_le_sum
            intro i hi
            have hd : f (i + 1) ≤ f i :=
              hanti (Nat.le_succ i)
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.mpr hd)]
            rw [neg_sub]
            exact mul_le_mul_of_nonneg_left
              (hB (i + 1)) (sub_nonneg.mpr hd)
      _ = B * (∑ i ∈ range (n - 1), (f i - f (i + 1))) := by
            rw [← sum_mul]
            ring
      _ = B * (f 0 - f (n - 1)) := by rw [htel]
  calc
    ‖f (n - 1) • (∑ i ∈ range n, z i) -
        ∑ i ∈ range (n - 1),
          (f (i + 1) - f i) • (∑ j ∈ range (i + 1), z j)‖
        ≤ ‖f (n - 1) • (∑ i ∈ range n, z i)‖ +
          ‖∑ i ∈ range (n - 1),
            (f (i + 1) - f i) • (∑ j ∈ range (i + 1), z j)‖ :=
          norm_sub_le _ _
    _ ≤ B * f (n - 1) + B * (f 0 - f (n - 1)) :=
      add_le_add hlast hsum
    _ = B * f 0 := by ring

/-- Shifted increment form: if the cumulative values themselves have norm at
most B, a weighted block of their increments has norm at most 2 B times the
first weight. -/
theorem norm_weighted_increment_block_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (f : ℕ → ℝ) (B : ℝ)
    (hA : ∀ n, ‖A n‖ ≤ B)
    (hf0 : ∀ n, 0 ≤ f n)
    (hanti : Antitone f)
    (m N : ℕ) :
    ‖∑ i ∈ range N,
        f (m + i) • (A (m + i + 1) - A (m + i))‖ ≤
      (2 * B) * f m := by
  let z : ℕ → E := fun i => A (m + i + 1) - A (m + i)
  let g : ℕ → ℝ := fun i => f (m + i)
  have hg0 : ∀ i, 0 ≤ g i := fun i => hf0 _
  have hganti : Antitone g := by
    intro i j hij
    exact hanti (Nat.add_le_add_left hij m)
  have hprefix (k : ℕ) :
      ∑ i ∈ range k, z i = A (m + k) - A m := by
    dsimp [z]
    simpa [Nat.add_assoc] using
      (sum_range_sub (fun i => A (m + i)) k)
  have hB2 : ∀ k, ‖∑ i ∈ range k, z i‖ ≤ 2 * B := by
    intro k
    rw [hprefix]
    calc
      ‖A (m + k) - A m‖ ≤ ‖A (m + k)‖ + ‖A m‖ :=
        norm_sub_le _ _
      _ ≤ B + B := add_le_add (hA _) (hA _)
      _ = 2 * B := by ring
  simpa [g, z] using
    (norm_weighted_range_le g z (2 * B) hg0 hganti hB2 N)

/-- The shifted negative real-power weights appearing in Dirichlet tails. -/
def powerWeight (b : ℝ) (n : ℕ) : ℝ :=
  Real.rpow ((n + 1 : ℕ) : ℝ) (-b)

theorem powerWeight_nonneg (b : ℝ) (n : ℕ) :
    0 ≤ powerWeight b n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem powerWeight_antitone (b : ℝ) (hb : 0 ≤ b) :
    Antitone (powerWeight b) := by
  intro m n hmn
  unfold powerWeight
  apply Real.rpow_le_rpow_of_nonpos
  · exact_mod_cast Nat.succ_pos m
  · exact_mod_cast Nat.succ_le_succ hmn
  · exact neg_nonpos.mpr hb

/-- Quantitative fixed-power block estimate. -/
theorem norm_power_weighted_increment_block_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (B b : ℝ)
    (hA : ∀ n, ‖A n‖ ≤ B)
    (hb : 0 ≤ b)
    (m N : ℕ) :
    ‖∑ i ∈ range N,
        powerWeight b (m + i) •
          (A (m + i + 1) - A (m + i))‖ ≤
      (2 * B) * powerWeight b m :=
  norm_weighted_increment_block_le
    A (powerWeight b) B hA (powerWeight_nonneg b)
      (powerWeight_antitone b hb) m N

end AHVRPNTFixedTailBanachAbel
end LanglandsAssembly
