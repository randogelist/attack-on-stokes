/- Adapted from Level.Descent.Coupling.BinaryPeriod by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.FairPair

/-!
# A finite correction for the chance of merging soon

The sum of the survival probabilities over a fixed number of steps
has one-step drift equal to the chance of merging in that time.
-/

@[expose] public section
namespace Fuse.Couple
open Finset Linear

theorem split_bits (n : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ range (2*n), f r) = (∑ r ∈ range n, f (2*r)) +
      ∑ r ∈ range n, f (2*r+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ (fun r => f (2*r)), sum_range_succ (fun r => f (2*r+1))]
    ring

theorem walk_low (n r b : ℕ) (hb : b < 2) (p : Pt) :
    walk (n+1) (2*r+b) p = walk n r (adv b p) := by
  rw [walk, show (2*r+b)%2 = b by omega, show (2*r+b)/2 = r by omega]

theorem survive_step (n : ℕ) (p q : Pt) : 2 * survive (n+1) p q =
    survive n (adv 0 p) (adv 0 q) + survive n (adv 1 p) (adv 1 q) := by
  unfold survive
  rw [pow_succ' (2:ℕ), split_bits, pow_succ' (2:ℝ)]
  have h (r : ℕ) (v : Pt) : walk (n+1) (2*r) v = walk n r (adv 0 v) := by
    simpa using walk_low n r 0 (by decide) v
  simp only [h, walk_low n _ 1 (by decide)]
  ring_nf

theorem survive_nonneg (n : ℕ) (p q : Pt) : 0 ≤ survive n p q := by
  unfold survive
  exact div_nonneg (sum_nonneg (fun i _ => by split <;> norm_num)) (by positivity)

theorem survive_same (n : ℕ) (p : Pt) : survive n p p = 0 := by
  simp [survive]

theorem survive_zero {p q : Pt} (hd : p ≠ q) : survive 0 p q = 1 := by
  simp [survive,walk,hd]

theorem survive_le (n : ℕ) (p q : Pt) : survive n p q ≤ 1 := by
  unfold survive
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  apply le_trans (b := ∑ _r ∈ range (2^n), (1:ℝ))
  · exact sum_le_sum (fun i _ => by split <;> norm_num)
  simp

theorem survive_drop {p q : Pt} {n r : ℕ} (hr : r < 2^n)
    (he : walk n r p = walk n r q) :
    1 ≤ 2^n * (1 - survive n p q) := by
  let f (i : ℕ) := if walk n i p = walk n i q then (0:ℝ) else 1
  have hmem := mem_range.mpr hr
  have h : (∑ i ∈ range (2^n), f i) + 1 ≤ (2:ℝ)^n := by
    rw [← add_sum_erase _ _ hmem, show f r = 0 by simp [f,he], zero_add]
    have hle : (∑ i ∈ (range (2^n)).erase r, f i) ≤
        ∑ _i ∈ (range (2^n)).erase r, (1:ℝ) := by
      exact sum_le_sum fun i _ => by unfold f; split <;> norm_num
    refine (add_le_add hle le_rfl).trans ?_
    have hpos : 1 ≤ (2:ℕ)^n := Nat.one_le_two_pow
    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hmem, card_range, Nat.cast_sub hpos]
    push_cast
    linarith
  change 1 ≤ (2:ℝ)^n * (1-(∑ i ∈ range (2^n), f i)/2^n)
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  linarith only [h]

theorem future_nonneg (p q : Pt) : 0 ≤ future p q :=
  sum_nonneg fun n _ => survive_nonneg n p q

theorem future_le (p q : Pt) : future p q ≤ (trial:ℝ) := by
  exact (sum_le_sum (s := range trial) fun n _ => survive_le n p q).trans (by simp)

theorem future_step {p q : Pt} (hd : p ≠ q) :
    future (adv 0 p) (adv 0 q) + future (adv 1 p) (adv 1 q) +
      2 * (1 - survive trial p q) = 2 * future p q := by
  unfold future
  rw [← sum_add_distrib, sum_congr rfl (fun i _ => (survive_step i p q).symm), ← mul_sum]
  have h := sum_range_succ' (fun i => survive i p q) trial
  rw [sum_range_succ,survive_zero hd] at h
  linarith only [h]

end Fuse.Couple
end
