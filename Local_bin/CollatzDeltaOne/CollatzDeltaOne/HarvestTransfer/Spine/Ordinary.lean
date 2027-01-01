import CollatzDeltaOne.HarvestTransfer.Spine.Parity
import CollatzDeltaOne.HarvestTransfer.Spine.Clock

/-! Ordinary Monks counts and the finite deadline minimum. -/
namespace CollatzDeltaOne.HarvestTransfer
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000

def defect (δ : ℝ) : ℝ := δ^2 * (1-δ)

def Quantified (δ : ℝ) (k : ℕ) : Prop :=
  defect δ ≤ 1-δ ∧ 1-δ ≤ 2^(2*k)*defect δ ∧ (defect δ = 0 ↔ δ = 1)

theorem quantitative {δ : ℝ} (k : ℕ) (hl : (1:ℝ)/2^k < δ) (hu : δ ≤ 1) :
    defect δ ≤ 1-δ ∧ 1-δ ≤ 2^(2*k)*defect δ ∧ (defect δ = 0 ↔ δ = 1) := by
  have hp : (0 : ℝ) < δ := lt_trans (by positivity) hl
  have hq := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).mp hl
  have hs : (1 : ℝ) ≤ (δ * 2^k)^2 := by
    simpa only [one_mul, sq] using mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hq.le
  have lo : defect δ ≤ 1-δ := by
    have hsq : δ^2 ≤ 1 := by
      simpa only [one_mul, sq] using mul_self_le_mul_self hp.le hu
    exact (mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hu)).trans_eq (one_mul _)
  have hi : 1-δ ≤ 2^(2*k)*defect δ := by
    calc
      _ = 1 * (1-δ) := (one_mul _).symm
      _ ≤ (δ * 2^k)^2 * (1-δ) := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu)
      _ = _ := by
        unfold defect
        rw [Nat.mul_comm 2 k, pow_mul]
        ring
  refine ⟨lo, hi, ?_⟩
  constructor
  · intro hz
    rw [hz, mul_zero] at hi
    exact le_antisymm hu (sub_nonpos.mp hi)
  · rintro rfl
    simp [defect]

/-- Number of indices j < n for which the start 3j+2 has yet to hit 1 by time T. -/
def misses (T n : ℕ) : ℕ :=
  ((range n).filter (fun j => ¬ byTime T (3*j+2))).card

def minMisses (n : ℕ) : ℕ := n - apCount 3 2 n

private theorem ap32_le (n : ℕ) : apCount 3 2 n ≤ n := by
  unfold apCount
  exact (card_filter_le _ _).trans_eq (card_range n)

private theorem common_time (n : ℕ) :
    ∃ T : ℕ, ∀ j < n, reachesOne (3*j+2) → byTime T (3*j+2) := by
  induction n with
  | zero =>
    exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ n ih =>
    obtain ⟨T, ht⟩ := ih
    by_cases h : reachesOne (3*n+2)
    · obtain ⟨k, hk⟩ := h
      refine ⟨T+k, ?_⟩
      intro j hj hr
      by_cases he : j = n
      · subst j
        exact ⟨k, by omega, hk⟩
      · obtain ⟨m, hm, hm'⟩ := ht j (by omega) hr
        exact ⟨m, by omega, hm'⟩
    · refine ⟨T, ?_⟩
      intro j hj hr
      by_cases he : j = n
      · subst j
        exact (h hr).elim
      · exact ht j (by omega) hr

theorem misses_split (T n : ℕ) :
    ((range n).filter (fun j => byTime T (3*j+2))).card + misses T n = n := by
  unfold misses
  rw [card_filter_add_card_filter_not, card_range]

/-- The minimum over all deadlines is attained at a common finite time. -/
theorem min_misses (n : ℕ) :
    IsLeast (Set.range (fun T => misses T n)) (minMisses n) := by
  constructor
  · obtain ⟨T, ht⟩ := common_time n
    refine ⟨T, ?_⟩
    have he : (range n).filter (fun j => byTime T (3*j+2)) =
        (range n).filter (fun j => reachesOne (3*j+2)) := by
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hj, hit⟩
        exact ⟨hj, reaches_of_byTime hit⟩
      · exact fun ⟨hj, hr⟩ => ⟨hj, ht j hj hr⟩
    have h := misses_split T n
    rw [he] at h
    change apCount 3 2 n + misses T n = n at h
    change misses T n = n - apCount 3 2 n
    exact (Nat.sub_eq_of_eq_add (h.symm.trans (Nat.add_comm _ _))).symm
  · rintro _ ⟨T, rfl⟩
    have h : ((range n).filter (fun j => byTime T (3*j+2))).card ≤ apCount 3 2 n := by
      unfold apCount
      apply card_le_card
      intro j hj
      obtain ⟨hj, hit⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, reaches_of_byTime hit⟩
    have hs := misses_split T n
    change n - apCount 3 2 n ≤ misses T n
    exact (Nat.sub_le_sub_left h n).trans_eq
      (Nat.sub_eq_of_eq_add (hs.symm.trans (Nat.add_comm _ _)))

theorem min_identity (n : ℕ) : minMisses n = n + count n - count (2*n) := by
  unfold minMisses
  rw [← ap32_count n, Nat.add_sub_add_right]

/-- The single progression needed for the ordinary numerical branch
follows from the ordinary density by exact subtraction at 2n and n. -/
theorem ap32_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) := by
  unfold HasDensity at hd
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h₂ : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h := (h₂.mul (hd.comp ht)).sub hd
  rw [show 2*δ-δ = δ by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change 2 * ((count (2*n) : ℝ) / ((2*n : ℕ) : ℝ)) - (count n : ℝ)/n =
    (apCount 3 2 n : ℝ)/n
  rw [← ap32_count n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_div_assoc (2 : ℝ), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), add_div,
    add_sub_cancel_right]

theorem ordinary_limit_of_density {δ : ℝ} (ha : HasDensity δ) :
    Tendsto (fun n : ℕ => (count n : ℝ)^2 * minMisses n / (n : ℝ)^3)
      atTop (𝓝 (defect δ)) := by
  have hap := ap32_limit ha
  unfold HasDensity at ha
  have hm : Tendsto (fun n : ℕ => (minMisses n : ℝ) / n) atTop (𝓝 (1-δ)) := by
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    refine (one.sub hap).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    change 1 - (apCount 3 2 n : ℝ)/n = (minMisses n : ℝ)/n
    unfold minMisses
    rw [Nat.cast_sub (ap32_le n), sub_div, div_self hn'.ne']
  unfold defect
  refine ((ha.pow 2).mul hm).congr' (Eventually.of_forall fun n => ?_)
  change ((count n : ℝ)/n)^2 * ((minMisses n : ℝ)/n) =
    (count n : ℝ)^2 * minMisses n / (n : ℝ)^3
  rw [div_pow, div_mul_div_comm, ← pow_succ (n : ℝ) 2]


end
end CollatzDeltaOne.HarvestTransfer
