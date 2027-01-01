import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Monks

/-!
The best number of misses is attained by a single finite deadline for
each prefix. The optimal deadline may depend on the prefix.
-/
namespace CollatzDeltaOne.StrongestBound.Unconditional
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

def byTime (T x : ℕ) : Prop := ∃ k : ℕ, k ≤ T ∧ step^[k] x = 1

def timedCount (n T : ℕ) : ℕ :=
  ((range n).filter (fun i => byTime T (3*i+2))).card

def misses (n T : ℕ) : ℕ := n - timedCount n T

def bestMiss (n : ℕ) : ℕ := n - apCount 3 2 n

private theorem covers (n : ℕ) :
    ∃ T : ℕ, ∀ i < n, reachesOne (3*i+2) → byTime T (3*i+2) := by
  have pick : ∀ i : ℕ, ∃ t : ℕ, reachesOne (3*i+2) → step^[t] (3*i+2) = 1 := by
    intro i
    by_cases h : reachesOne (3*i+2)
    · obtain ⟨k,hk⟩ := h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose t ht using pick
  refine ⟨(range n).sup t, ?_⟩
  intro i hi hx
  exact ⟨t i, Finset.le_sup (f := t) (mem_range.mpr hi), ht i hx⟩

private theorem timed_le (n T : ℕ) : timedCount n T ≤ apCount 3 2 n := by
  unfold timedCount apCount
  apply card_le_card
  intro i hi
  obtain ⟨h, k, _, hk⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h, k, hk⟩

theorem attained (n : ℕ) : IsLeast (Set.range (misses n)) (bestMiss n) := by
  constructor
  · obtain ⟨T, ht⟩ := covers n
    have hc : apCount 3 2 n ≤ timedCount n T := by
      unfold apCount timedCount
      apply card_le_card
      intro i hi
      obtain ⟨h, hh⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h, ht i (mem_range.mp h) hh⟩
    exact ⟨T, by rw [misses, bestMiss, Nat.le_antisymm (timed_le n T) hc]⟩
  · rintro a ⟨T, rfl⟩
    exact Nat.sub_le_sub_left (timed_le n T) n

theorem best_exact (n : ℕ) : bestMiss n = n + count n - count (2*n) := by
  unfold bestMiss
  have h := monks_split n
  omega

theorem monks_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) := by
  unfold HasDensity at hd
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id
  have c : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h := (c.mul (hd.comp h2)).sub hd
  rw [show 2*δ - δ = δ by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (apCount 3 2 n : ℝ) + (count n : ℝ) = (count (2*n) : ℝ) := by
    exact_mod_cast monks_split n
  change 2 * ((count (2*n) : ℝ) / ((2*n : ℕ) : ℝ)) - (count n : ℝ) / n =
    (apCount 3 2 n : ℝ) / n
  rw [Nat.cast_mul, Nat.cast_ofNat, ← hc]
  field_simp [hp.ne'] <;> ring

theorem miss_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (bestMiss n : ℝ) / n) atTop (𝓝 (1 - δ)) := by
  have c : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine (c.sub (monks_limit hd)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change 1 - (apCount 3 2 n : ℝ) / n = (bestMiss n : ℝ) / n
  rw [bestMiss, Nat.cast_sub (ap_le 3 2 n), sub_div, div_self hp.ne']

def defect (n : ℕ) : ℝ := (count n : ℝ)^2 * (bestMiss n : ℝ) / (n : ℝ)^3

theorem defect_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto defect atTop (𝓝 (δ^2 * (1-δ))) := by
  have hm := miss_limit hd
  unfold HasDensity at hd
  refine ((hd.pow 2).mul hm).congr' (Eventually.of_forall ?_)
  intro n
  change ((count n : ℝ) / n)^2 * ((bestMiss n : ℝ) / n) = defect n
  rw [defect, div_pow, div_mul_div_comm, show (n : ℝ)^3 = (n : ℝ)^2 * n by ring]

theorem zero_iff_one {δ : ℝ} (hd : HasDensity δ) (hp : 0 < δ) :
    Tendsto defect atTop (𝓝 0) ↔ δ = 1 := by
  constructor
  · intro h
    have he := tendsto_nhds_unique (defect_limit hd) h
    have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hp.ne')
    exact (sub_eq_zero.mp hz).symm
  · intro h
    subst δ
    simpa only [sub_self, mul_zero] using defect_limit hd

end
end CollatzDeltaOne.StrongestBound.Unconditional
