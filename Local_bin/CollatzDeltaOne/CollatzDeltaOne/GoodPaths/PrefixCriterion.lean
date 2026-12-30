import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Witness

/-!
Test strict positivity using finite ordinary orbits. This file is
independent of the GoodPaths proof of positivity. The reverse direction
uses the existing density limit, even if witnesses are only available
on arbitrarily large prefixes.
-/
namespace CollatzDeltaOne.GoodPaths
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- B is a common denominator. The witness horizon may depend on X. -/
def PrefixTest (B X : ℕ) : Prop :=
  ∃ T : ℕ, X ≤ B * (witnessed X T).card

def AllPrefixes : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ X : ℕ, 0 < X → PrefixTest B X

def CofinalPrefixes : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ N : ℕ, ∃ X : ℕ, N < X ∧ PrefixTest B X

theorem witnessed_subset_hits (X T : ℕ) :
    witnessed X T ⊆ Inverse.hits X := by
  intro n hn
  obtain ⟨hi,k,_,hk⟩ := (mem_witnessed X T n).mp hn
  obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hi
  exact (CollatzDeltaOne.mem_hits X n).mpr ⟨hu,hp,k,hk⟩

/-- The comparison itself involves only two finite natural numbers. -/
def RatioTest (a b X : ℕ) : Prop :=
  ∃ T : ℕ, a * X ≤ b * (witnessed X T).card

theorem ratio_iff_hits (a b X : ℕ) :
    RatioTest a b X ↔ a * X ≤ b * (Inverse.hits X).card := by
  constructor
  · rintro ⟨T,hT⟩
    exact hT.trans (Nat.mul_le_mul_left b
      (Finset.card_le_card (witnessed_subset_hits X T)))
  · intro h
    obtain ⟨T,hT⟩ := witnessed_eq X
    exact ⟨T,by rw [hT]; exact h⟩

theorem ratio_iff_share (a : ℕ) {b X : ℕ} (hb : 0 < b) (hx : 0 < X) :
    RatioTest a b X ↔ (a:ℝ) / b ≤ share X := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  rw [ratio_iff_hits, hits_count, share, div_le_div_iff₀ hb' hx',
    mul_comm _ (b:ℝ)]
  simp only [← Nat.cast_mul, Nat.cast_le]

theorem test_iff_hits (B X : ℕ) :
    PrefixTest B X ↔ X ≤ B * (Inverse.hits X).card := by
  simpa only [RatioTest, PrefixTest, one_mul] using ratio_iff_hits 1 B X

theorem test_iff_share {B X : ℕ} (hB : 0 < B) (hX : 0 < X) :
    PrefixTest B X ↔ 1 / (B:ℝ) ≤ share X := by
  simpa only [RatioTest, PrefixTest, one_mul, Nat.cast_one] using ratio_iff_share 1 hB hX

private theorem first_hit {X : ℕ} (hx : 0 < X) : 1 ≤ (Inverse.hits X).card := by
  have hh : hit 1 := ⟨by decide,0,rfl⟩
  exact Finset.card_pos.mpr ⟨1,(CollatzDeltaOne.mem_hits X 1).mpr ⟨hx,hh⟩⟩

theorem all_of_positive (h : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY) :
    AllPrefixes := by
  obtain ⟨δ,hδ,_,hlim⟩ := h
  have ht : Tendsto share atTop (𝓝 δ) := hlim
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : 0 < (m:ℝ) := lt_trans (one_div_pos.mpr hδ) hm
  have hs : 1 / (m:ℝ) < δ := by
    rw [div_lt_iff₀ hm0, mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hs))
  have hm' : 0 < m := Nat.cast_pos.mp hm0
  refine ⟨max N m, hm'.trans_le (le_max_right N m), ?_⟩
  intro X hx
  rw [test_iff_hits]
  by_cases hn : N ≤ X
  · have hu : 1 / (m:ℝ) < share X := hN X hn
    have htest := (test_iff_share hm' hx).mpr hu.le
    exact ((test_iff_hits m X).mp htest).trans
      (Nat.mul_le_mul_right _ (le_max_right N m))
  · calc
      X ≤ max N m * 1 := by
        rw [Nat.mul_one]
        exact (lt_of_not_ge hn).le.trans (le_max_left N m)
      _ ≤ _ := Nat.mul_le_mul_left _ (first_hit hx)

theorem cofinal_of_all (h : AllPrefixes) : CofinalPrefixes := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun N => ⟨N+1,Nat.lt_succ_self N,h (N+1) (Nat.succ_pos N)⟩⟩

/-- Preserve the actual denominator when passing to the limit. -/
theorem floor_of_cofinal {B : ℕ} (hB : 0 < B)
    (h : ∀ N : ℕ, ∃ X : ℕ, N < X ∧ PrefixTest B X) :
    ∃ δ : ℝ, 1 / (B:ℝ) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hlim⟩ := CollatzDeltaOne.prefix_limit
  have ht : Tendsto share atTop (𝓝 δ) := hlim
  refine ⟨δ,?_,hu,ht⟩
  by_contra! hsmall
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hsmall))
  obtain ⟨X,hX,hw⟩ := h N
  have hlt : share X < 1 / (B:ℝ) := hN X hX.le
  exact (not_lt_of_ge ((test_iff_share hB ((Nat.zero_le N).trans_lt hX)).mp hw)) hlt

theorem positive_of_cofinal (h : CofinalPrefixes) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨B,hB,hw⟩ := h
  obtain ⟨δ,hl,hu,ht⟩ := floor_of_cofinal hB hw
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  exact ⟨δ,(one_div_pos.mpr hp).trans_le hl,hu,ht⟩

theorem positive_iff_all :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ AllPrefixes :=
  ⟨all_of_positive,fun h => positive_of_cofinal (cofinal_of_all h)⟩

theorem positive_iff_cofinal :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ CofinalPrefixes :=
  ⟨fun h => cofinal_of_all (all_of_positive h),positive_of_cofinal⟩

#print axioms CollatzDeltaOne.GoodPaths.positive_iff_all
#print axioms CollatzDeltaOne.GoodPaths.positive_iff_cofinal

end
end CollatzDeltaOne.GoodPaths
