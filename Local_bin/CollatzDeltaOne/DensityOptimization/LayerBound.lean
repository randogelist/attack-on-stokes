import CollatzDeltaOne.Positive.LayerJoint
import CollatzDeltaOne.Positive.EnergyCert
import CollatzDeltaOne.Positive.SharpOrdinary

/-! Final bound from the sum of offset contributions across layers. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Averaged
open Filter Topology FixedNaturalDensity
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

def start : ℕ := 2^5694
def cost11 : ℝ := 2^33858

def loss (C : ℝ) : ℝ :=
  rateScale * jointCost 9 C + rateScale * Effective.geom 9 (99/100)

private theorem loss_bound {C : ℝ} (hc : 2^160 ≤ C) :
    4 * loss C ≤ (2:ℝ)^306 * C := by
  norm_num [loss, jointCost, rateScale, Effective.geom,
    ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]
  linarith only [hc]

theorem budget : 4 * loss cost11 ≤ (start : ℝ)^6 := by
  have hc : 2^160 ≤ cost11 :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 160 ≤ 33858)
  apply (loss_bound hc).trans
  have he (n j : ℕ) (h : 306 + j ≤ n*6) :
      (2:ℝ)^306 * (2:ℝ)^j ≤ ((2^n : ℕ) : ℝ)^6 := by
    rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) h
  exact he 5694 33858 (by decide)

theorem uniform :
    0 ≤ loss cost11 ∧ ∀ t : ℕ, 50000 ≤ t → ∀ y : ℕ,
    value t y ≤ value (t+1) y + loss cost11 / ((t:ℝ)+1)^7 := by
  obtain ⟨ha, he⟩ := joint_bound 9 cost11 (by unfold cost11; positivity) Energy.power11
  obtain ⟨hb, hg⟩ := Effective.geom_bound 9 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨by unfold loss rateScale; positivity, rate_of_constants he hg⟩

theorem main : 0 < floorAt start ∧
    ∃ δ : ℝ, floorAt start ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ start :=
    le_trans (by decide : 50000 ≤ (2:ℕ)^16)
      (Nat.pow_le_pow_right (by decide) (by decide : 16 ≤ 5694))
  exact ⟨floorAt_pos _, close_seventh ht uniform.1 budget uniform.2⟩

def denom : ℕ := denomAt start

theorem ordinary_witnesses :
    ∀ᶠ X : ℕ in atTop, ∃ T : ℕ, X < denom * (witnessed X T).card := by
  obtain ⟨_,δ,hl,_,ht⟩ := main
  exact witnesses_of_limit denom (denom_pos start) ((recip_lt start).trans_le hl) ht

/-- All input definitions exposed in the theorem statement. -/
theorem ordinary_density :
    ∃ δ : ℝ,
      1 / (8 * Real.log (4/3) * (4:ℝ)^(3^((2:ℕ)^5694-1))) ≤ δ ∧
      δ ≤ 1 ∧ Tendsto (fun X : ℕ =>
        (DensityCounts.count (fun n => 0 < n ∧ ∃ k, CollatzDensity.ordinaryOrbit k n = 1)
          (X+1) : ℝ) / X) atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := main
  rw [closed_form, start] at hd
  exact ⟨δ,hd,hu,ht⟩

theorem positive_prefix_limit :
    0 < denom ∧ ∃! δ : ℝ, 1 / (denom:ℝ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := main
  refine ⟨denom_pos start,δ,⟨(recip_lt start).trans_le hd,hu,ht⟩,?_⟩
  intro b hb
  exact tendsto_nhds_unique hb.2.2 ht

#print axioms main
#print axioms ordinary_density
#print axioms ordinary_witnesses
#print axioms positive_prefix_limit
end CollatzDeltaOne.Positive.Sharp.Averaged
end
