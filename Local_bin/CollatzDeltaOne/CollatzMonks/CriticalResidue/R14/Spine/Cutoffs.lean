import CollatzMonks.CriticalResidue.Spine.Transfer

namespace CollatzMonks.CriticalResidue.R14
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- Positive inclusive counts, with the extra unit from the r13 conclusion. -/
def Cutoffs (K : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 3 * (n+1) ≤ K * count n

def Sample (K j : ℕ) : Prop :=
  ∃ T : ℕ, j+1 ≤ timedCount T (K*j/3)

def Samples (K : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → Sample K j

theorem timed_le_count (T n : ℕ) : timedCount T n ≤ count n := by
  unfold timedCount count
  apply card_le_card
  intro i hi
  obtain ⟨hl, hh⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hl, hitBy_eventual hh⟩

theorem count_mono {m n : ℕ} (hmn : m ≤ n) : count m ≤ count n := by
  unfold count
  apply card_le_card
  intro i hi
  obtain ⟨hl, hh⟩ := mem_filter.mp hi
  obtain ⟨h1, h2⟩ := mem_Icc.mp hl
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2.trans hmn⟩, hh⟩

theorem timed_one_le (T : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ timedCount T n := by
  unfold timedCount
  exact card_pos.mpr ⟨1, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, ⟨0, Nat.zero_le _, rfl⟩⟩⟩

private theorem common (n : ℕ) :
    ∃ T : ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ n → reachesOne i → hitBy T i := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro i hi hj he
    omega
  | succ n ih =>
    obtain ⟨T, ht⟩ := ih
    by_cases h : reachesOne (n+1)
    · obtain ⟨k, hk⟩ := h
      refine ⟨max T k, ?_⟩
      intro i hi hj he
      rcases lt_or_eq_of_le hj with hl | rfl
      · exact hitBy_mono (le_max_left _ _) (ht i hi (Nat.le_of_lt_succ hl) he)
      · exact ⟨k, le_max_right _ _, hk⟩
    · refine ⟨T, ?_⟩
      intro i hi hj he
      rcases lt_or_eq_of_le hj with hl | rfl
      · exact ht i hi (Nat.le_of_lt_succ hl) he
      · exact False.elim (h he)

theorem count_attained (n : ℕ) : ∃ T : ℕ, timedCount T n = count n := by
  obtain ⟨T, ht⟩ := common n
  refine ⟨T, le_antisymm (timed_le_count T n) ?_⟩
  unfold count timedCount
  apply card_le_card
  intro i hi
  obtain ⟨hl, hh⟩ := mem_filter.mp hi
  obtain ⟨h1, h2⟩ := mem_Icc.mp hl
  exact mem_filter.mpr ⟨hl, ht i h1 h2 hh⟩

/-- At a failed cutoff n, the sample with index count n already fails. -/
theorem cutoffs_iff_samples {K : ℕ} (hk : 3 ≤ K) : Cutoffs K ↔ Samples K := by
  constructor
  · intro h j hj
    have h3 : 3 ≤ K*j := hk.trans (Nat.le_mul_of_pos_right _ hj)
    have hn : 1 ≤ K*j/3 := by omega
    have ha := h _ hn
    have hlt : K*j < K*count (K*j/3) := by omega
    obtain ⟨T, he⟩ := count_attained (K*j/3)
    refine ⟨T, ?_⟩
    rw [he]
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro h n hn
    by_contra hf
    have hle : K*count n/3 ≤ n := by omega
    have hp := (timed_one_le 0 hn).trans (timed_le_count 0 n)
    obtain ⟨T, ht⟩ := h (count n) hp
    have bad := ht.trans ((timed_le_count T _).trans (count_mono hle))
    omega

theorem floor_of_cutoffs {K : ℕ} (hk : 0 < K) (h : Cutoffs K)
    {δ : ℝ} (hd : HasDensity δ) : (3 : ℝ) / K ≤ δ := by
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr hk
  unfold HasDensity at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_div_iff₀ hK hn').mpr
  rw [mul_comm (count n : ℝ)]
  have he : 3 * n ≤ K * count n :=
    (Nat.mul_le_mul_left 3 (Nat.le_succ n)).trans (h n hn)
  exact_mod_cast he

end
end CollatzMonks.CriticalResidue.R14
