import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Dyadic prefix bounds imply summability with any positive power of decay. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Finset

/-- Use the prefix estimate at ε = t / 2. Each block [2^n, 2^(n+1))
then contributes at most C · 2^(t/2) · (2^(-t/2))^n. -/
theorem subpower_summable {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∑ k ∈ Finset.range (2 ^ n), u k) ≤ C * ((2 : ℝ) ^ n) ^ ε)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-t) * u k) := by
  obtain ⟨C, hC, hprefix⟩ := h (t / 2) (half_pos ht)
  let q : ℝ := 2 ^ (-(t / 2))
  let f : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ (-t) * u k
  let g : ℕ → ℝ := fun n => C * (2 : ℝ) ^ (t / 2) * q ^ n
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (half_pos ht))
  have hf : ∀ k, 0 ≤ f k := fun k =>
    mul_nonneg (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg k) zero_le_one) _) (hu k)
  have hg : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg zero_le_two _)) (pow_nonneg hq0 n)
  have hsum : Summable g :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C * (2 : ℝ) ^ (t / 2))
  have hblock (n : ℕ) : (∑ k ∈ Ico (2 ^ n) (2 ^ (n + 1)), f k) ≤ g n := by
    have hpos : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have hmass : (∑ k ∈ Ico (2 ^ n) (2 ^ (n + 1)), u k) ≤
        C * ((2 : ℝ) ^ (n + 1)) ^ (t / 2) := by
      refine le_trans ?_ (hprefix (n + 1))
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hk => mem_range.mpr (mem_Ico.mp hk).2) (fun k _ _ => hu k)
    have hpow : ((2 : ℝ) ^ n) ^ (-t) * ((2 : ℝ) ^ n) ^ (t / 2) = q ^ n := by
      rw [← Real.rpow_add hpos, show -t + t / 2 = -(t / 2) by ring,
        ← Real.rpow_natCast_mul zero_le_two, mul_comm (n : ℝ),
        Real.rpow_mul_natCast zero_le_two]
    calc
      (∑ k ∈ Ico (2 ^ n) (2 ^ (n + 1)), f k)
          ≤ ∑ k ∈ Ico (2 ^ n) (2 ^ (n + 1)), ((2 : ℝ) ^ n) ^ (-t) * u k := by
            refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hu k)
            have hk' : (2 : ℝ) ^ n ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
            exact Real.rpow_le_rpow_of_nonpos hpos
              (hk'.trans (le_add_of_nonneg_right zero_le_one)) (neg_nonpos.mpr ht.le)
      _ = ((2 : ℝ) ^ n) ^ (-t) * (∑ k ∈ Ico (2 ^ n) (2 ^ (n + 1)), u k) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ n) ^ (-t) * (C * ((2 : ℝ) ^ (n + 1)) ^ (t / 2)) :=
            mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hpos.le _)
      _ = g n := by
            unfold g
            rw [← hpow, pow_succ, Real.mul_rpow hpos.le zero_le_two]
            ring
  have hdyadic (n : ℕ) : (∑ k ∈ range (2 ^ n), f k) ≤ f 0 + ∑ j ∈ range n, g j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := pow_right_mono₀ one_le_two n.le_succ
      rw [← sum_range_add_sum_Ico f hle, sum_range_succ, ← add_assoc]
      exact add_le_add ih (hblock n)
  refine summable_of_sum_range_le (c := f 0 + ∑' n, g n) hf fun N => ?_
  calc
    (∑ k ∈ range N, f k) ≤ ∑ k ∈ range (2 ^ N), f k :=
      sum_le_sum_of_subset_of_nonneg (range_mono N.lt_two_pow_self.le) (fun k _ _ => hf k)
    _ ≤ f 0 + ∑ j ∈ range N, g j := hdyadic N
    _ ≤ f 0 + ∑' j, g j := add_le_add le_rfl (hsum.sum_le_tsum _ (fun j _ => hg j))

end Secondgen.Admission.OddURH
