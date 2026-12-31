import CollatzDeltaOne.Monks.Spine.Orbit

namespace CollatzDeltaOne.Monks

open Filter DensityCounts
open CollatzDensity (Predecessor OrdinaryTerminates)

set_option autoImplicit false

/-- All sufficiently long progression prefixes have a dense finite witness
set. The time bound may depend on the prefix. -/
def DenseIndices : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ T : ℕ,
    N ≤ c * (indices N T).card

/-- The project count has an exclusive upper cutoff. Strict inequality at
the inclusive cutoff X gives the desired bound at Y = X+1. -/
theorem lower_of_pos (hp : CX_pos) : PositiveLower (Predecessor 1) := by
  obtain ⟨δ, hd, _, ht⟩ := hp
  obtain ⟨c, hc⟩ := exists_nat_gt (2 / δ)
  have hcpos : (0 : ℝ) < (c : ℝ) := lt_trans (by positivity) hc
  have hprod : (2 : ℝ) < (c : ℝ) * δ := (div_lt_iff₀ hd).mp hc
  have hev : ∀ᶠ X : ℕ in atTop, δ / 2 <
      (count (Predecessor 1) (X + 1) : ℝ) / (X : ℝ) :=
    ht.eventually (Ioi_mem_nhds (half_lt_self hd))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hev
  refine ⟨c, by exact_mod_cast hcpos, B + 2, ?_⟩
  intro Y hY
  let X := Y - 1
  have hx : B ≤ X := by dsimp [X]; omega
  have hxp : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 0 < X by dsimp [X]; omega)
  have h1 := (lt_div_iff₀ hxp).mp (hB X hx)
  have h2 := mul_lt_mul_of_pos_left h1 hcpos
  have h3 := mul_lt_mul_of_pos_right hprod hxp
  have h4 : (X : ℝ) < (c : ℝ) * (count (Predecessor 1) (X+1) : ℝ) := by
    linarith only [h2, h3]
  have h5 : X < c * count (Predecessor 1) (X+1) := by exact_mod_cast h4
  have he : X+1 = Y := by dsimp [X]; omega
  rw [he] at h5
  omega

/-- Only the positive lower bound is used from here on. -/
theorem progression_lower (hl : PositiveLower (Predecessor 1)) :
    PositiveLower (fun i => OrdinaryTerminates (apTerm i)) := by
  have ho := positiveLower_odd hl (by
    intro n hn
    have hpos : 0 < 2*n := hn.1
    exact ⟨by omega, (double_outcome n).mp hn.2⟩)
  obtain ⟨c, hc, B, hB⟩ := ho
  refine ⟨c, hc, B, ?_⟩
  intro N hN
  refine (hB N hN).trans (Nat.mul_le_mul_left c ?_)
  apply count_inject (fun n => n / 2)
  · intro n hn hp
    have hodd : n % 2 = 1 := hp.2
    have hterm : OrdinaryTerminates n := hp.1.2
    refine ⟨by omega, (odd_outcome (n / 2)).mp ?_⟩
    rwa [show 2 * (n / 2) + 1 = n by omega]
  · intro x _ hx y _ hy he
    have hx' := hx.2
    have hy' := hy.2
    omega

theorem dense_of_lower (hl : PositiveLower (Predecessor 1)) : DenseIndices := by
  classical
  obtain ⟨c, hc, N₀, hN₀⟩ := progression_lower hl
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN
  let p := fun i => OrdinaryTerminates (apTerm i)
  let s := (members p N).toFinset
  have hm (i : ℕ) (hi : i ∈ s) : i < N ∧ p i :=
    (mem_members p N i).mp (List.mem_toFinset.mp hi)
  obtain ⟨T, ht⟩ := finite_deadline s apTerm (fun i hi => (hm i hi).2)
  have hsub : s ⊆ indices N T := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hm i hi).1, ht i hi⟩
  have he : s.card = count p N :=
    List.toFinset_card_of_nodup (members_nodup _ _)
  have hc' : count p N ≤ (indices N T).card := by
    rw [← he]
    exact Finset.card_le_card hsub
  exact ⟨T, (hN₀ N hN).trans (Nat.mul_le_mul_left c hc')⟩

theorem dense_of_pos (hp : CX_pos) : DenseIndices :=
  dense_of_lower (lower_of_pos hp)

end CollatzDeltaOne.Monks
