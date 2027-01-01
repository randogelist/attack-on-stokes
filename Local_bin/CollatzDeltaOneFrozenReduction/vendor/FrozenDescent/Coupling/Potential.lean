/- Adapted from Level.Descent.Coupling.Potential by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters

/-!
# A spread potential with variable holding costs

Index the increment from x to x+1 by x. The recurrence runs backwards
from the cutoff. Summing it over a moving interval keeps the contribution
of the fees proportional to the interval length plus one endpoint error.
-/

@[expose] public section

namespace Fuse.Linear

open Finset

private noncomputable def sweep : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, x => 2 * (1 + (fee x : ℝ) + fee (x + 2)) + 0.9 * sweep k (x + 1)

private lemma sweep_nonneg (k x : ℕ) : 0 ≤ sweep k x := by
  induction k generalizing x with
  | zero => simp [sweep]
  | succ k ih =>
    rw [sweep]
    have := ih (x + 1)
    positivity

private noncomputable def slope (N x : ℕ) : ℝ := sweep (N - x) x

private lemma slope_nonneg (N x : ℕ) : 0 ≤ slope N x := sweep_nonneg _ _

private lemma slope_zero {N x : ℕ} (hx : N ≤ x) : slope N x = 0 := by
  rw [slope, Nat.sub_eq_zero_of_le hx, sweep]

private lemma slope_step {N x : ℕ} (hx : x < N) :
    slope N x = 2 * (1 + (fee x : ℝ) + fee (x + 2)) + 0.9 * slope N (x + 1) := by
  unfold slope
  rw [show N - x = N - (x + 1) + 1 by omega, sweep]

private lemma slope_trim {N x k : ℕ} (hk : x + k = N) (b : ℕ) :
    ∑ i ∈ range b, slope N (x + i) =
      ∑ i ∈ range (min b k), slope N (x + i) := by
  symm
  refine sum_subset (range_mono (min_le_left b k)) ?_
  intro i hi hmi
  simp only [mem_range] at hi hmi
  exact slope_zero (by omega)

private lemma slope_sum {N x m : ℕ} (hm : x + m ≤ N) :
    ∑ i ∈ range m, slope N (x + i) =
      2 * ((m : ℝ) + (∑ i ∈ range m, (fee (x + i) : ℝ)) +
        (∑ i ∈ range m, (fee (x + 2 + i) : ℝ))) +
      0.9 * ∑ i ∈ range m, slope N (x + 1 + i) := by
  calc
    _ = ∑ i ∈ range m, (2 * (1 + (fee (x + i) : ℝ) + fee (x + 2 + i)) +
          0.9 * slope N (x + 1 + i)) := by
      refine sum_congr rfl ?_
      intro i hi
      have := mem_range.mp hi
      rw [slope_step (by omega : x + i < N),
        show x + i + 2 = x + 2 + i by omega, show x + i + 1 = x + 1 + i by omega]
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]

private lemma interval_bound {N a : ℕ} (ha : (0 : ℝ) < a)
    (hs : ∀ x b : ℕ, x + b ≤ N + 2 → ∑ i ∈ range b, fee (x + i) ≤ 6 * b + 1024 * a)
    (k x : ℕ) (hk : x + k = N) (b : ℕ) :
    ∑ i ∈ range b, slope N (x + i) ≤ 4096 * ((b : ℝ) + 1024 * a) := by
  have hr (z m : ℕ) (hz : z + m ≤ N + 2) :
      ∑ i ∈ range m, (fee (z + i) : ℝ) ≤ 6 * (m : ℝ) + 1024 * a := by
    exact_mod_cast hs z m hz
  induction k generalizing x b with
  | zero =>
    rw [slope_trim hk b, show min b 0 = 0 by omega, range_zero, sum_empty]
    positivity
  | succ k ih =>
    let m := min b (k + 1)
    have hm : x + m ≤ N := by unfold m; omega
    have hb : (m : ℝ) ≤ b := by exact_mod_cast (min_le_left b (k + 1))
    rw [slope_trim hk b, slope_sum hm]
    have hnext := ih (x + 1) (by omega) m
    linarith only [hnext, hr x m (by omega), hr (x + 2) m (by omega), hb, ha,
      Nat.cast_nonneg (α := ℝ) m]

/-- The two adjacent fees are paid by a single step of the potential,
while a forced block has total cost controlled by its length and scale. -/
theorem potential_exists {L a : ℕ} (s : Scale L a)
    (hs : ∀ x b : ℕ, x + b ≤ cap L + 2 → ∑ i ∈ range b, fee (x + i) ≤ 6 * b + 1024 * a) :
    ∃ f : ℕ → ℝ, Potential L a f := by
  refine ⟨fun i => ∑ j ∈ range i, slope (cap L) j, ?_⟩
  constructor
  · simp
  · exact fun _ => sum_nonneg fun j _ => slope_nonneg _ j
  · intro i hi hcap
    cases i with
    | zero => omega
    | succ j =>
      simp only [Nat.succ_sub_one]
      rw [sum_range_succ (n := j + 1), sum_range_succ (n := j)]
      have hw := slope_step (by omega : j < cap L)
      linarith only [hw, slope_nonneg (cap L) (j + 1),
        Nat.cast_nonneg (α := ℝ) (fee j), Nat.cast_nonneg (α := ℝ) (fee (j + 2))]
  · intro x y b hx _ hy
    calc
      _ ≤ ∑ j ∈ range (x + b), slope (cap L) j :=
        sum_le_sum_of_subset_of_nonneg (range_mono hy) fun j _ _ => slope_nonneg _ j
      _ ≤ _ := by
        rw [sum_range_add]
        exact add_le_add_right
          (interval_bound (by exact_mod_cast s.one) hs (cap L - x) x (by omega) b) _

end Fuse.Linear

end
