import CollatzDeltaOne.FrozenReduction.Unconditional.Spine.Ramp
import CollatzDeltaOne.PrimeTransfer.Prices.RefinedDensity

/-! No deadline hypothesis. The average over ternary units and the
weighted estimate are unchanged. Only the covering paths change. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.RampBound
open CollatzDeltaOne.Positive.Effective
open Filter Topology CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def rank : ℕ := 540000000032863353475
def bound : ℝ := 2544000 / 1000000 * floorAt rank

theorem cover (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^ChainBound.estimate.rank] ∧
      ∃ k : ℕ, k < 2*3^(rank-1) ∧ orbit k z = 4 := by
  obtain ⟨z,k,hk,hz,ho⟩ := Shortcut.Ramp.reach (s := ChainBound.s)
    (d := 32863353448) (b := 23) (by decide) (by decide) (by decide) hy
  rw [← show rank-1 = ChainBound.s+(32863353448+2)+23 by decide] at hk
  rw [← show ChainBound.estimate.rank = 2*ChainBound.s+1 by decide] at hz
  exact ⟨z,hz,k,hk,ho⟩

theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) : bound ≤ δ :=
  ShortPaths.lower_from ChainBound.estimate rank cover hd

theorem gain : ChainBound.bound < bound :=
  mul_lt_mul_of_pos_left
    (CollatzDeltaOne.PrimeTransfer.Improved.floor_gain (r := rank) (s := ChainBound.rank) (by decide))
    (by norm_num : (0:ℝ) < 2544000/1000000)

/- ShortPaths.decimal with a closer upper approximation for log₁₀ 3. -/
set_option exponentiation.threshold 100000 in
theorem decimal {q N k : ℕ} (hq : q - 1 < 91526*k) (hN : 43669*k ≤ N) :
    1 / (10:ℝ)^((10:ℕ)^N) < floorAt q := by
  have hp : (3:ℕ)^(q-1) + 1 ≤ (10:ℕ)^N := by
    apply Nat.succ_le_of_lt
    refine lt_of_lt_of_le (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hq) ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hN)
    rw [pow_mul (3:ℕ), pow_mul (10:ℕ)]
    exact Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^91526 ≤ 10^43669) _
  have hd : 16 * drift < 10 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  unfold floorAt
  rw [div_div]
  refine one_div_lt_one_div_of_lt (mul_pos (by positivity) drift_pos) ?_
  calc
    _ = ((2:ℝ)^2)^(3^(q-1)) * (16 * drift) := by
      rw [pow_mul (2:ℝ) 2, mul_comm 16, mul_assoc]
    _ < ((2:ℝ)^2)^(3^(q-1)) * 10 := mul_lt_mul_of_pos_left hd (by positivity)
    _ ≤ (10:ℝ)^(3^(q-1)) * 10 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = (10:ℝ)^(3^(q-1)+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp

theorem floor_lt : 1 / (10:ℝ)^((10:ℕ)^257645477803412276883) < bound := by
  have hf : floorAt rank ≤ bound :=
    le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  exact lt_of_lt_of_le (decimal (q := rank) (N := 257645477803412276883) (k := 5899962852444807) (by decide) (by decide)) hf

#print axioms gain
#print axioms lower
#print axioms floor_lt
end CollatzDeltaOne.Positive.Windows.RampBound
end
