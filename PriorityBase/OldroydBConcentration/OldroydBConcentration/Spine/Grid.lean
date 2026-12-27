import OldroydBConcentration.Spine.Defs

/-!
Right-closed cells for the ratio of a vertex index to its positive shift.
The allocation lemma keeps the pair estimate independent of the run partition.
-/

namespace OldroydBConcentration

open Finset

def grid (M n i : ℕ) : ℕ := (M * i - 1) / n

noncomputable def rate (M K : ℕ) (Q : ℕ → ℕ → ℕ) (n i : ℕ) : ℝ :=
  (Q (grid M n i % M) (min (grid M n i / M) K) : ℝ) / 1000000000

private theorem quotient_bounds {n : ℕ} (hn : 0 < n) (x : ℕ) :
    x / n * n ≤ x ∧ x < (x / n + 1) * n := by
  have hd := Nat.mod_add_div x n
  have hr := Nat.mod_lt x hn
  rw [Nat.mul_comm n (x / n)] at hd
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem quotient_unique {n x q : ℕ} (hn : 0 < n)
    (hl : q * n ≤ x) (hu : x < (q + 1) * n) : x / n = q := by
  obtain ⟨hlo, hhi⟩ := quotient_bounds hn x
  apply le_antisymm
  · by_contra ht
    have hh : q + 1 ≤ x / n := by omega
    exact (not_le_of_gt hu) ((Nat.mul_le_mul_right n hh).trans hlo)
  · by_contra ht
    have hh : x / n + 1 ≤ q := by omega
    exact (not_le_of_gt hhi) ((Nat.mul_le_mul_right n hh).trans hl)

private theorem quotient_step {n : ℕ} (hn : 0 < n) (x k : ℕ) :
    (x + k * n) / n = x / n + k := by
  obtain ⟨hl, hu⟩ := quotient_bounds hn x
  apply quotient_unique hn
  · rw [Nat.add_mul]
    omega
  · rw [show x / n + k + 1 = x / n + 1 + k by omega,
      Nat.add_mul (x / n + 1) k n]
    omega

private theorem remainder_step {n : ℕ} (hn : 0 < n) (x k : ℕ) :
    (x + k * n) % n = x % n := by
  have hl := Nat.mod_add_div (x + k * n) n
  have hr := Nat.mod_add_div x n
  rw [quotient_step hn x k, Nat.mul_add, Nat.mul_comm n k] at hl
  omega

/-- Subtraction of one assigns an exact cell boundary to the preceding cell. -/
theorem grid_spec {M n i : ℕ} (hm : 0 < M) (hn : 0 < n) (hi : 0 < i) :
    grid M n i * n < M * i ∧ M * i ≤ (grid M n i + 1) * n := by
  have hp := Nat.mul_pos hm hi
  obtain ⟨hl, hu⟩ := quotient_bounds hn (M * i - 1)
  unfold grid
  omega

theorem grid_step {M n i : ℕ} (hm : 0 < M) (hn : 0 < n) (hi : 0 < i) (k : ℕ) :
    grid M n (i + k * n) = grid M n i + k * M := by
  have hp := Nat.mul_pos hm hi
  have h : M * (i + k * n) - 1 = (M * i - 1) + k * M * n := by
    rw [Nat.mul_add, ← Nat.mul_assoc M k n, Nat.mul_comm M k]
    omega
  unfold grid
  rw [h, quotient_step hn]

/-- Every step preserves the fractional cell and advances the column by one,
up to the constant tail beginning at K. -/
theorem rate_step {M K n i : ℕ} {Q : ℕ → ℕ → ℕ}
    (hm : 0 < M) (hn : 0 < n) (hi : 0 < i) (k : ℕ) :
    rate M K Q n (i + k * n) =
      (Q (grid M n i % M) (min (grid M n i / M + k) K) : ℝ) / 1000000000 := by
  unfold rate
  rw [grid_step hm hn hi k, remainder_step hm, quotient_step hm]

/-- The two orders of an unordered pair contribute the two pieces of the
allocation. The diagonal is included in the same calculation. -/
theorem allocation_of_pair {p : ℕ → ℕ → ℝ}
    (h : ∀ i n : ℕ, 0 < n → n ≤ i →
      (i : ℝ)^2 + (i : ℝ)*n + (n : ℝ)^2 ≤
        p n i * i * Real.sqrt ((i : ℝ)*(i+n)) +
        p i n * n * Real.sqrt ((n : ℝ)*(i+n))) : Allocation p := by
  intro N x hx
  have pair (i n : ℕ) (hi : 0 < i) (hn : 0 < n) :
      (i : ℝ)^2 + (i : ℝ)*n + (n : ℝ)^2 ≤
        p n i * i * Real.sqrt ((i : ℝ)*((i : ℝ)+n)) +
        p i n * n * Real.sqrt ((n : ℝ)*((i : ℝ)+n)) := by
    rcases le_total n i with hni | hin
    · simpa only [Nat.cast_add] using h i n hn hni
    · have hrev : (n : ℝ)^2 + (n : ℝ)*i + (i : ℝ)^2 ≤
          p i n * n * Real.sqrt ((n : ℝ)*((n : ℝ)+i)) +
          p n i * i * Real.sqrt ((i : ℝ)*((n : ℝ)+i)) := by
        simpa only [Nat.cast_add] using h n i hi hin
      rw [add_comm (n : ℝ) (i : ℝ)] at hrev
      linarith only [hrev]
  let F : ℕ → ℕ → ℝ := fun n i => x n * (p n i * (u x i * u x (i + n)))
  calc
    C N x ≤ ∑ i ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (F i n + F n i) := by
      unfold C
      refine sum_le_sum fun i hi => sum_le_sum fun n hn => ?_
      have hk := pair i n (mem_Icc.mp hi).1 (mem_Icc.mp hn).1
      rw [Real.sqrt_mul (Nat.cast_nonneg i), Real.sqrt_mul (Nat.cast_nonneg n)] at hk
      have hm : 0 ≤ ((i : ℝ) + n) * x i * x n * x (i + n) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hx i)) (hx n)) (hx _)
      have hh := mul_le_mul_of_nonneg_right hk hm
      dsimp only [F, u]
      rw [Nat.add_comm n i, Nat.cast_add]
      linarith only [hh]
    _ = 2 * ∑ n ∈ Icc 1 N, x n * weight p x n (Icc 1 N) := by
      have swap : (∑ i ∈ Icc 1 N, ∑ n ∈ Icc 1 N, F n i) =
          ∑ i ∈ Icc 1 N, ∑ n ∈ Icc 1 N, F i n := sum_comm
      simp only [sum_add_distrib]
      rw [swap, ← two_mul]
      simp only [F, weight, mul_sum]

end OldroydBConcentration
