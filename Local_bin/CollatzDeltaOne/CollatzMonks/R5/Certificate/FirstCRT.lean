import CollatzMonks.R5.Certificate.CRT

/-! A concrete CRT witness. Only precision one is asserted here. -/
noncomputable section
namespace CollatzMonks.R5.Certificate
open AnnihilatorPNT CollatzDeltaOne.PrimeTransfer
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private theorem misses_three : misses 3 = 0 := by
  have hd : Nat.find (drift_witness 3) = 22 := by
    rw [Nat.find_eq_iff]
    constructor
    · decide
    · intro i hi
      interval_cases i <;> decide
  have hr : Nat.find (margin_witness 3) = 3 := by
    rw [Nat.find_eq_iff]
    constructor
    · decide
    · intro i hi
      interval_cases i <;> decide
  have ht : clock 3 = 25 := by rw [clock, hd, hr]
  have hj : J 3 25 = 0 := by decide
  rw [misses, frac, ht, hj]
  simp

private theorem rootMean_three (u : ℝ) :
    rootMean 3 u = Real.log 3 * AnnihilatorPNT.bernoulli (3 * u) / 3 := by
  have h2 : ¬ IsPrimeRoot 2 := fun h => (by decide : ¬ 3 ≤ (2 : ℕ)) h.2.1
  have hp : Nat.Prime 3 := by decide
  have h3 : IsPrimeRoot 3 := by
    change Agreement.Root 3
    refine ⟨hp, le_rfl, ?_⟩
    rintro ⟨p, h, hle, he⟩
    have hl := Agreement.step_large h hle
    rw [he] at hl
    omega
  have hi : Finset.Icc 2 3 = ({2,3} : Finset ℕ) := by decide
  rw [rootMean, W, stair, Nat.floor_natCast, hi]
  simp [weight, h2, h3, primeWeight, hp]

/-- At X = m = 3, the only root is 3 and the six starts all hit by time 25.
The excluded interval for k = 1 is the singleton {1/2}. -/
theorem first_crt_witness : CRTWitness 1 3 3 := by
  have hlog : (18:ℝ) / 25 < Real.log 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_gt_d9]
  refine ⟨by decide, le_rfl, ?_, ?_⟩
  · intro u h₁ h₂
    norm_num at h₁
    have hu : u = 1/2 := le_antisymm h₂ h₁
    have hf : ⌊(3:ℝ) * (1/2)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
    have hb : AnnihilatorPNT.bernoulli (3 * (1/2)) = -1/12 := by
      rw [AnnihilatorPNT.bernoulli, Int.fract, hf]
      norm_num
    rw [hu, rootMean_three, hb]
    linarith only [hlog]
  · rw [misses_three, zero_div, rootMean_three, mul_zero, AnnihilatorPNT.bernoulli_zero]
    linarith only [hlog]

end CollatzMonks.R5.Certificate
end
