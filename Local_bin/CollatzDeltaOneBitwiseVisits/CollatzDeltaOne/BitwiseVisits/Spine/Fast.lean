import CollatzDeltaOne.BitwiseVisits.Spine.Base

/-!
Amplify the strict interval count while preserving the first hit and both
bounds on the trajectory. The proof uses no distributional hypotheses.
-/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

def Fast (x : ℕ) : Prop :=
  ∃ t ≤ ⌊(10.42818 : ℝ) * Real.log x⌋₊, step^[t] x = 1 ∧
    (∀ i < t, step^[i] x ≠ 1) ∧
    ((range t).filter (fun i => Odd (step^[i] x))).card ≤
      ⌊(3.47606 : ℝ) * Real.log x⌋₊

def fastCount (n : ℕ) : ℕ := ((Icc 1 n).filter Fast).card

def odds (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => Odd x ∧ Fast x)

def band (n : ℕ) : Finset ℕ :=
  (range n).filter (fun x => n < 3*x ∧ Odd x ∧ Fast x)

def IntervalBound (K : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ K * (band n).card

theorem fastCount_le_count (n : ℕ) : fastCount n ≤ count n := by
  unfold fastCount count
  apply card_le_card
  intro x hx
  obtain ⟨hi, t, _, ht, _⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hi, t, ht⟩

private theorem fast_one : Fast 1 := by
  refine ⟨0, Nat.zero_le _, rfl, ?_, ?_⟩
  · intro i hi
    exact (Nat.not_lt_zero i hi).elim
  · simp

private theorem one_le_odds (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (odds n).card := by
  apply Finset.card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, ⟨0, by decide⟩, fast_one⟩⟩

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

/-- Prepending a halving uses one ordinary step and no odd departure. -/
theorem fast_double {x : ℕ} (hx : 1 ≤ x) (h : Fast x) : Fast (2*x) := by
  obtain ⟨t, ht, h1, hf, hc⟩ := h
  have hs : step (2*x) = x := by unfold step; split <;> omega
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0 : ℝ) < x := zero_lt_one.trans_le hx'
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    calc
      (1 : ℝ) / 2 = 1 - (2 : ℝ)⁻¹ := by norm_num
      _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hm : Real.log ((2*x : ℕ) : ℝ) = Real.log 2 + Real.log x := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne']
  refine ⟨t + 1, ?_, ?_, ?_, ?_⟩
  · have ht' : (t : ℝ) ≤ 10.42818 * Real.log x :=
      (Nat.le_floor_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10.42818)
        (Real.log_nonneg hx'))).mp ht
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one, hm]
    rw [add_comm (Real.log 2), mul_add]
    exact add_le_add ht' (le_trans (by norm_num : (1 : ℝ) ≤ 10.42818 * (1/2))
      (mul_le_mul_of_nonneg_left hl (by norm_num)))
  · rw [Function.iterate_succ_apply, hs, h1]
  · intro i hi
    cases i with
    | zero =>
      change 2*x ≠ 1
      omega
    | succ i =>
      rw [Function.iterate_succ_apply, hs]
      exact hf i (by omega)
  · let s := (range t).filter (fun i => Odd (step^[i] x))
    have hsub : (range (t+1)).filter (fun i => Odd (step^[i] (2*x))) ⊆
        s.image Nat.succ := by
      intro i hi
      obtain ⟨hi, ho⟩ := mem_filter.mp hi
      have hi' := mem_range.mp hi
      cases i with
      | zero =>
        change Odd (2*x) at ho
        obtain ⟨k, hk⟩ := ho
        omega
      | succ i =>
        rw [Function.iterate_succ_apply, hs] at ho
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), ho⟩, rfl⟩
    refine (card_le_card hsub).trans (card_image_le.trans (hc.trans ?_))
    apply Nat.floor_mono
    rw [hm]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hl))
      (by norm_num)

private theorem all_split (n : ℕ) :
    (odds n).card + fastCount (n/2) ≤ fastCount n := by
  let s := (Icc 1 (n/2)).filter Fast
  let f : ℕ → ℕ := fun x => 2*x
  have hi : Function.Injective f := by
    intro x y he
    change 2*x = 2*y at he
    omega
  have hc : (s.image f).card = fastCount (n/2) := card_image_of_injective s hi
  have hd : Disjoint (odds n) (s.image f) := by
    refine disjoint_left.mpr ?_
    intro x h g
    obtain ⟨y, _, rfl⟩ := mem_image.mp g
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2.1
    change 2*y = 2*k+1 at hk
    omega
  rw [← hc, ← card_union_of_disjoint hd]
  unfold fastCount
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨hi', _, hh⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi', hh⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy', hr⟩ := mem_filter.mp hy
    obtain ⟨hl,hu⟩ := mem_Icc.mp hy'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by change 1 ≤ 2*y; omega,
      by change 2*y ≤ n; omega⟩, fast_double hl hr⟩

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

theorem finite_all {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K) (n : ℕ) :
    1 ≤ n → 3 * (n+1) ≤ K * fastCount n := by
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
    {δ : ℝ} (hd : Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)) :
    (3 : ℝ) / K ≤ δ := by
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ge_of_tendsto hd ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_div_iff₀ hK hn').mpr
  rw [mul_comm (count n : ℝ)]
  have he : 3 * n ≤ K * count n :=
    (Nat.mul_le_mul_left 3 (Nat.le_succ n)).trans
      ((finite_all hk h n hn).trans (Nat.mul_le_mul_left K (fastCount_le_count n)))
  exact_mod_cast he

end
end CollatzDeltaOne.BitwiseVisits
