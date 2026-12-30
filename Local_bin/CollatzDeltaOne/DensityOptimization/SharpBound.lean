import CollatzDeltaOne.Positive.SharpJoint
import CollatzDeltaOne.Positive.SharpRate

/-! Order twelve for primitive coefficients and order nine for the histogram. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp
open Filter Topology
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

def depth : ℕ := 2^493253
def loss (C : ℝ) : ℝ :=
  rateScale * jointCost 9 C + rateScale * Effective.geom 9 (99/100)

theorem loss_small {C : ℝ} (hc : 1 ≤ C) :
    4 * loss C ≤ (2:ℝ)^414 * C := by
  norm_num [loss, jointCost, rateScale, Effective.geom, expConstant, Nat.factorial]
  linarith only [hc]

theorem budget : 4 * loss coeffCost ≤ (depth : ℝ)^6 := by
  have hc : 1 ≤ coeffCost := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  apply (loss_small hc).trans
  have he (n j : ℕ) (h : 414 + j = n*6) :
      (2:ℝ)^414 * (2:ℝ)^j = ((2^n : ℕ) : ℝ)^6 := by
    rw [← pow_add, h, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  exact (he 493253 (12*246592) (by decide)).le

theorem uniform :
    0 ≤ loss coeffCost ∧ ∀ t : ℕ, 50000 ≤ t → ∀ y : ℕ,
    value t y ≤ value (t+1) y + loss coeffCost / ((t:ℝ)+1)^7 := by
  obtain ⟨hc, hf⟩ := coeff_bound
  obtain ⟨ha, he⟩ := joint_bound 9 coeffCost hc hf
  obtain ⟨hb, hg⟩ := Effective.geom_bound 9 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨by unfold loss rateScale; positivity, rate_of_constants he hg⟩

theorem close_seventh {T : ℕ} {L : ℝ} (ht : 50000 ≤ T)
    (hl : 0 ≤ L) (hb : 4*L ≤ (T:ℝ)^6)
    (hs : ∀ t : ℕ, 50000 ≤ t → ∀ y : ℕ,
      value t y ≤ value (t+1) y + L / ((t:ℝ)+1)^7) :
    ∃ δ : ℝ, floorAt T ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hk : L / (T:ℝ)^5 / (T:ℝ) ≤ 1/4 := by
    field_simp
    linarith only [hb]
  refine close_at (by omega : 2 ≤ T) (div_nonneg hl (by positivity)) hk ?_
  intro t h y
  have hm : (T:ℝ) ≤ (t:ℝ)+1 := (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  apply (hs t (ht.trans h) y).trans
  refine add_le_add le_rfl ?_
  calc
    _ = L / ((t:ℝ)+1)^5 / ((t:ℝ)+1)^2 := by field_simp <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hl
      (pow_pos hp _) (pow_le_pow_left₀ hp.le hm 5)) (by positivity)

theorem main : 0 < floorAt depth ∧
    ∃ δ : ℝ, floorAt depth ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ depth :=
    le_trans (by decide : 50000 ≤ (2:ℕ)^16)
      (Nat.pow_le_pow_right (by decide) (by decide : 16 ≤ 493253))
  exact ⟨floorAt_pos _, close_seventh ht uniform.1 budget uniform.2⟩

#print axioms budget
#print axioms uniform
#print axioms main
end CollatzDeltaOne.Positive.Sharp
end
