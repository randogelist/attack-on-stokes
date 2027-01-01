import CollatzDeltaOne.BitwiseVisits.Spine.Fast
import CollatzDeltaOne.BitwiseVisits.Spine.Inclusive
import CollatzDeltaOne.BitwiseVisits.Spine.Defect

/-! Mathlib-only reduction. No upstream Collatz import in this subgraph. -/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 2400000

def fastRatio (n : ℕ) : ℝ := (fastCount n : ℝ) / n

theorem fast_liminf {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K) :
    (3 : ℝ) / K ≤ liminf fastRatio atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop fastRatio := by
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hc : fastCount n ≤ n := by
      unfold fastCount
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    unfold fastRatio
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
    rw [one_mul]
    exact_mod_cast hc
  refine le_liminf_of_le hb.isCoboundedUnder_flip ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold fastRatio
  apply (div_le_div_iff₀ hK hn').mpr
  rw [mul_comm (fastCount n : ℝ)]
  have he := (Nat.mul_le_mul_left 3 (Nat.le_succ n)).trans (finite_all hk h n hn)
  exact_mod_cast he

/-- All conclusions about the original centered clock have an explicit hypothesis. -/
theorem centered_of_bounds {δ : ℝ} (hu : δ ≤ 1) (hl : (3:ℝ) / 2^38053 ≤ δ)
    (h : CenteredLaw δ) :
    Tendsto (fun n : ℕ => (hits n : ℝ) / n) atTop (𝓝 (δ/2)) ∧
    fastQuote.val < liminf (fun n : ℕ => (hits n : ℝ) / n) atTop ∧
    Tendsto centeredProduct atTop (𝓝 (defect δ)) ∧
    (WX02 ↔ δ = 1) ∧ (WX02 ↔ Tendsto centeredProduct atTop (𝓝 0)) := by
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) hl
  have ht := centered_limit hu h
  have hw := wx02_iff hu h
  refine ⟨hits_limit h, ?_, ht, hw, hw.trans (zero_limit_iff hp ht).symm⟩
  rw [(hits_limit h).liminf_eq]
  exact fast_lt_half.trans_le
    (div_le_div_of_nonneg_right (intervalQuote_eq.trans_le hl) (by norm_num))

/-- The density conclusion is independent of the centered law. -/
theorem from_interval {δ : ℝ} (hi : IntervalBound (2^38053))
    (ha : AllProgressions δ) :
    HasDensity δ ∧ δ ≤ 1 ∧ (3 : ℝ) / 2^38053 ≤ δ ∧
    (2097144939978432975608869 : ℝ) / 10^14244 < δ ∧
    (1 : ℝ) / 2^47237 < δ ∧
    (1048572469989216487804434 : ℝ) / 10^14244 < δ ∧
    (1 : ℝ) / 2^47238 < δ := by
  have hd := inclusive ha
  have hl : (3 : ℝ) / 2^38053 ≤ δ := by
    have h := density_floor (K := 2^38053) (by decide +kernel) hi hd
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  exact ⟨hd, upper ha, hl, floor_comparison hl⟩

end
end CollatzDeltaOne.BitwiseVisits
