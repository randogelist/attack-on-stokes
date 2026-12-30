import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Witness

/-! A single strict count inequality through every positive inclusive cutoff
is equivalent to positive natural density once the prefix limit exists. -/
namespace CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
open Filter Topology
set_option autoImplicit false

def Counts (c : ℕ) : Prop :=
  ∀ Y : ℕ, 0 < Y → Y < c * DensityCounts.count hit (Y+1)

private theorem ratio_test {c Y : ℕ} (n : ℕ) (hc : 0 < c) (hY : 0 < Y) :
    1 / (c : ℝ) < (n : ℝ) / (Y : ℝ) ↔ Y < c * n := by
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hY' : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  rw [div_lt_div_iff₀ hc' hY', one_mul, mul_comm (n : ℝ) (c : ℝ),
    ← Nat.cast_mul, Nat.cast_lt]

private theorem share_test {c Y : ℕ} (hc : 0 < c) (hY : 0 < Y) :
    1 / (c : ℝ) < share Y ↔ Y < c * DensityCounts.count hit (Y+1) :=
  ratio_test (DensityCounts.count hit (Y+1)) hc hY

theorem lower_of_counts {c : ℕ} (hc : 0 < c) (h : Counts c) {δ : ℝ}
    (ht : Tendsto share atTop (𝓝 δ)) : 1 / (c : ℝ) ≤ δ := by
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with Y hY
  exact ((share_test hc hY).mpr (h Y hY)).le

/-- At small cutoffs the starting value 1 already contributes one hit. -/
private theorem count_one {Y : ℕ} (hY : 0 < Y) :
    1 ≤ DensityCounts.count hit (Y+1) := by
  rw [← hits_count]
  exact Finset.card_pos.mpr ⟨1, (mem_hits Y 1).mpr ⟨hY, zero_lt_one, 0, rfl⟩⟩

theorem positive_iff_counts :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ ∃ c : ℕ, 0 < c ∧ Counts c := by
  constructor
  · rintro ⟨δ,hδ,_,ht⟩
    change Tendsto share atTop (𝓝 δ) at ht
    obtain ⟨d,hd⟩ := exists_nat_gt (1 / δ)
    have hd' : (0 : ℝ) < d := (one_div_pos.mpr hδ).trans hd
    have hb : 1 / (d : ℝ) < δ := by
      rw [div_lt_iff₀ hd', mul_comm]
      exact (div_lt_iff₀ hδ).mp hd
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hb))
    have hdpos : 0 < d := Nat.cast_pos.mp hd'
    refine ⟨max d N, hdpos.trans_le (le_max_left d N), ?_⟩
    intro Y hY
    rcases le_or_gt N Y with hn | hn
    · exact ((share_test hdpos hY).mp (hN Y hn)).trans_le
        (Nat.mul_le_mul_right _ (le_max_left d N))
    · refine (hn.trans_le (le_max_right d N)).trans_le ?_
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (max d N) (count_one hY)
  · rintro ⟨c,hc,h⟩
    obtain ⟨A,_,_,hu,ht⟩ := density_limit
    have hp : (0 : ℝ) < 1 / (c : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hc)
    exact ⟨A / drift, hp.trans_le (lower_of_counts hc h ht), hu, ht⟩

end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
