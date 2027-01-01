import CollatzMonks.CriticalResidue.Spine.Base

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! Adapted from the project's StrongestBound.Unconditional r6 amplification.
The variable K prevents large closed powers from entering the inductions. -/

def odds (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => Odd x ∧ reachesOne x)

def band (n : ℕ) : Finset ℕ :=
  (range n).filter (fun x => n < 3*x ∧ Odd x ∧ reachesOne x)

def IntervalBound (K : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ K * (band n).card

private theorem one_le_odds (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (odds n).card := by
  apply Finset.card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, ⟨0, by decide⟩, ⟨0, rfl⟩⟩⟩

private theorem odd_split (n : ℕ) :
    (odds (n/3)).card + (band (n+1)).card ≤ (odds n).card := by
  have hd : Disjoint (odds (n/3)) (band (n+1)) := by
    refine disjoint_left.mpr ?_
    intro x h g
    have hu := (mem_Icc.mp (mem_filter.mp h).1).2
    have hl := (mem_filter.mp g).2.1
    omega
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨hi, ho⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, by omega⟩, ho⟩
  · obtain ⟨hi,hl,ho⟩ := mem_filter.mp h
    have hu := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ho⟩

private theorem double_hit {x : ℕ} (h : reachesOne x) : reachesOne (2*x) := by
  obtain ⟨k, hk⟩ := h
  have hs : step (2*x) = x := by unfold step; split <;> omega
  exact ⟨k+1, by rw [Function.iterate_succ_apply, hs, hk]⟩

private theorem all_split (n : ℕ) :
    (odds n).card + count (n/2) ≤ count n := by
  let s := (Icc 1 (n/2)).filter reachesOne
  let f : ℕ → ℕ := fun x => 2*x
  have hi : Function.Injective f := by
    intro x y he
    change 2*x = 2*y at he
    omega
  have hc : (s.image f).card = count (n/2) := card_image_of_injective s hi
  have hd : Disjoint (odds n) (s.image f) := by
    refine disjoint_left.mpr ?_
    intro x h g
    obtain ⟨y, _, rfl⟩ := mem_image.mp g
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2.1
    change 2*y = 2*k+1 at hk
    omega
  rw [← hc, ← card_union_of_disjoint hd]
  unfold count
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨hi', _, hh⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi', hh⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy', hr⟩ := mem_filter.mp hy
    obtain ⟨hl,hu⟩ := mem_Icc.mp hy'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by change 1 ≤ 2*y; omega, by change 2*y ≤ n; omega⟩, double_hit hr⟩

theorem finite_odds {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K) (n : ℕ) :
    1 ≤ n → 3 * (n+1) ≤ 2 * (K * (odds n).card) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 2
    · have h1 := Nat.mul_le_mul_left K (one_le_odds n hn)
      rw [Nat.mul_one] at h1
      omega
    · have h1 := ih (n/3) (by omega) (by omega)
      have h2 := h (n+1) (by omega)
      have h3 := Nat.mul_le_mul_left K (odd_split n)
      rw [Nat.mul_add] at h3
      omega

/-- Two disjoint subsets suffice. No assumption on the fate of any other start. -/
theorem finite_all {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K) (n : ℕ) :
    1 ≤ n → 3 * (n+1) ≤ K * count n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have ho := finite_odds hk h n hn
    have hs := Nat.mul_le_mul_left K (all_split n)
    rw [Nat.mul_add] at hs
    by_cases small : n = 1
    · have h1 := Nat.mul_le_mul_left K (one_le_odds n hn)
      rw [Nat.mul_one] at h1
      omega
    · have hr := ih (n/2) (by omega) (by omega)
      omega

theorem density_floor {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K)
    {δ : ℝ} (hd : HasDensity δ) : (3 : ℝ) / K ≤ δ := by
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold HasDensity at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_div_iff₀ hK hn').mpr
  rw [mul_comm (count n : ℝ)]
  have he : 3 * n ≤ K * count n :=
    (Nat.mul_le_mul_left 3 (Nat.le_succ n)).trans (finite_all hk h n hn)
  exact_mod_cast he

end
end CollatzMonks.CriticalResidue
