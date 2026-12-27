import LihWang.WX02.Spine.Matching
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Division-free transfer from bounds on matchings of sizes 1 through n−1. -/

namespace LihWang.WX02
open Finset
variable {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

def WeightedTest (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (U t : ℝ) : Prop :=
  (∑ i ∈ range m, excess A i * wt m t i) ≤
    U * ∑ i ∈ range m, reference m i * wt m t i

def TotalTest (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (U : ℝ) : Prop :=
  (∑ i ∈ range m, excess A i) ≤ U * ∑ i ∈ range m, reference m i

theorem weighted_of_prefix {U t : ℝ}
    (h : PrefixBound m (excess A) (reference m) U)
    (ht : 0 ≤ t) (hu : t ≤ 1 / 2) : WeightedTest A U t :=
  prefix_weighted h (wt m t) (fun i _ => wt_nonneg ht hu m i)
    (fun i hi => wt_decreases ht hu i hi)

theorem weighted_mid_of_total {U : ℝ} (h : TotalTest A U) :
    WeightedTest A U (1 / 2) := by
  have he (f : ℕ → ℝ) :
      (∑ i ∈ range m, f i * wt m (1 / 2) i) =
        (∑ i ∈ range m, f i) * (1 / 2 : ℝ) ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [wt_mid (mem_range.mp hi)]
  unfold WeightedTest
  rw [he, he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num) m)

theorem weighted_to_chord {U t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2)
    (htest : WeightedTest A U t) (hpay : U ≤ profile A 1 - 1) :
    line A t ≤ (1 - t) * d (m + 1) + t * A.permanent := by
  have hd := d_pos (m + 1) (Nat.succ_pos _)
  rw [profile_one, le_sub_iff_add_le, le_div_iff₀ hd] at hpay
  have hc : U * d (m + 1) ≤ A.permanent - d (m + 1) := by
    linarith only [hpay]
  have hw : 0 ≤ 1 - t^m :=
    sub_nonneg.mpr (pow_le_one₀ ht (by linarith : t ≤ 1))
  unfold WeightedTest at htest
  rw [reference_total, ← mul_assoc] at htest
  apply sub_nonneg.mp
  rw [gap_identity_raw]
  exact mul_nonneg ht (sub_nonneg.mpr
    (htest.trans (mul_le_mul_of_nonneg_right hc hw)))

theorem prefix_to_chord {U : ℝ} (htest : PrefixBound m (excess A) (reference m) U)
    (hpay : U ≤ profile A 1 - 1) : HalfChord A :=
  fun _ ht hu => weighted_to_chord ht hu (weighted_of_prefix htest ht hu) hpay

/-- The lower estimate at t=1 is a separate input from the comparison
of the shorter matchings. A negative U is allowed. -/
theorem payment_of_log {U E : ℝ} (he : Real.exp E ≤ profile A 1)
    (hgate : Real.log (1 + max U 0) ≤ E) : U ≤ profile A 1 - 1 := by
  have hp : (0 : ℝ) < 1 + max U 0 := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  have h := (Real.exp_le_exp.mpr hgate).trans he
  rw [Real.exp_log hp] at h
  linarith only [h, le_max_left U 0]

theorem prefix_of_log_gate {U E : ℝ}
    (htest : PrefixBound m (excess A) (reference m) U)
    (he : Real.exp E ≤ profile A 1)
    (hgate : Real.log (1 + max U 0) ≤ E) : HalfChord A :=
  prefix_to_chord htest (payment_of_log he hgate)

end LihWang.WX02
