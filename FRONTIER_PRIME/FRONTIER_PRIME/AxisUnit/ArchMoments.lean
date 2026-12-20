import FRONTIER_PRIME.AxisUnit.LogBasic
import FRONTIER_PRIME.AxisUnit.LogMinus
import FRONTIER_PRIME.AxisUnit.LogPlus

/-! Scaled logarithmic moments. Subtracting the log t integral first
cancels the last reciprocal in each even harmonic sum. -/

noncomputable section
namespace FrontierPrime.AU
set_option autoImplicit false

private theorem arch_index (k : ℕ) : ((2 * (k + 2) - 1 : ℕ) : ℝ) + 1 = s k := by
  rw [Nat.cast_sub (show 1 ≤ 2 * (k + 2) by omega), Nat.cast_one, sub_add_cancel,
    Nat.cast_mul, Nat.cast_two, s]

private theorem arch_harmonic {j : ℕ} (hj : 1 ≤ j) :
    (harmonic j : ℝ) = (harmonic (j - 1) : ℝ) + (j : ℝ)⁻¹ := by
  have h := harmonic_succ (j - 1)
  rw [Nat.sub_add_cancel hj] at h
  rw [h, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]

theorem log_moment (k : ℕ) :
    scale k * moment k logProfile = 1 + 1 / s k := by
  have h : moment k logProfile =
      -(∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * (k + 2) - 1) * Real.log t) := by
    unfold moment logProfile
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show 2 * (k + 2) - 1 = 2 * k + 3 by omega, pow_add, mul_neg, mul_assoc]
  have hs : 0 < s k := by unfold s; positivity
  rw [h, log_power, arch_index, scale]
  field_simp <;> ring

private def archDiff (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, t ^ n * Real.log (f t) - t ^ n * Real.log t

private theorem minus_diff (n : ℕ) :
    archDiff n (fun t => 1 - t) = -(harmonic n : ℝ) / ((n : ℝ) + 1) := by
  unfold archDiff
  rw [intervalIntegral.integral_sub (log_minus_integrable n) (log_power_integrable n),
    log_minus_integral, log_power, harmonic_succ n, Rat.cast_add, Rat.cast_inv,
    Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

private theorem minus_split (k : ℕ) :
    moment k minusProfile =
      archDiff (2 * (k + 2) - 1) (fun t => 1 - t) -
        archDiff (2 * (k + 2)) (fun t => 1 - t) := by
  have hi := fun n : ℕ => (log_minus_integrable n).sub (log_power_integrable n)
  unfold moment minusProfile archDiff
  rw [← intervalIntegral.integral_sub (hi (2 * (k + 2) - 1)) (hi (2 * (k + 2)))]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
    show 2 * (k + 2) = 2 * k + 3 + 1 by omega, pow_succ t (2 * k + 3), pow_add t (2 * k) 3]
  ring

theorem minus_moment (k : ℕ) :
    scale k * moment k minusProfile = 1 - (harmonic (2 * (k + 2) - 1) : ℝ) := by
  have hs : 0 < s k := by unfold s; positivity
  have hs1 : 0 < s k + 1 := by positivity
  have hn : ((2 * (k + 2) : ℕ) : ℝ) = s k := by rw [Nat.cast_mul, Nat.cast_two, s]
  rw [scale, minus_split, minus_diff, minus_diff, arch_index,
    arch_harmonic (show 1 ≤ 2 * (k + 2) by omega), hn]
  field_simp <;> ring

private theorem plus_diff_even (j : ℕ) :
    archDiff (2 * j) (fun t => 1 + t) =
      (2 * Real.log 2 - (harmonic (2 * j) : ℝ) + (harmonic j : ℝ)) / ((2 : ℝ) * j + 1) := by
  unfold archDiff
  rw [intervalIntegral.integral_sub (log_plus_integrable (2 * j)) (log_power_integrable (2 * j)),
    log_plus_integral, log_power, harmonic_succ (2 * j), Rat.cast_add, Rat.cast_inv,
    Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_two]
  field_simp <;> ring

private theorem plus_diff_odd {j : ℕ} (hj : 1 ≤ j) :
    archDiff (2 * j - 1) (fun t => 1 + t) =
      ((harmonic (2 * j) : ℝ) - (harmonic j : ℝ)) / ((2 : ℝ) * j) +
        1 / ((2 : ℝ) * j) ^ 2 := by
  unfold archDiff
  rw [intervalIntegral.integral_sub (log_plus_integrable (2 * j - 1))
      (log_power_integrable (2 * j - 1)), log_plus_odd hj, log_power,
    Nat.cast_sub (show 1 ≤ 2 * j by omega), Nat.cast_one, sub_add_cancel, Nat.cast_mul,
    Nat.cast_two]
  ring

private theorem plus_split (k : ℕ) :
    moment k plusProfile =
      archDiff (2 * (k + 2) - 1) (fun t => 1 + t) +
        archDiff (2 * (k + 2)) (fun t => 1 + t) := by
  have hi := fun n : ℕ => (log_plus_integrable n).sub (log_power_integrable n)
  unfold moment plusProfile archDiff
  rw [← intervalIntegral.integral_add (hi (2 * (k + 2) - 1)) (hi (2 * (k + 2)))]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
    show 2 * (k + 2) = 2 * k + 3 + 1 by omega, pow_succ t (2 * k + 3), pow_add t (2 * k) 3]
  ring

theorem plus_moment (k : ℕ) :
    scale k * moment k plusProfile =
      1 + 2 * s k * Real.log 2 + (harmonic (2 * (k + 2) - 1) : ℝ) -
        (harmonic (k + 2 - 1) : ℝ) := by
  have hs : 0 < s k := by unfold s; positivity
  have hs1 : 0 < s k + 1 := by positivity
  have hj : 1 ≤ k + 2 := by omega
  have hj' : (harmonic (k + 2) : ℝ) = (harmonic (k + 2 - 1) : ℝ) + 2 * (s k)⁻¹ := by
    rw [arch_harmonic hj, s, mul_inv_rev]
    ring
  have hn : ((2 * (k + 2) : ℕ) : ℝ) = s k := by rw [Nat.cast_mul, Nat.cast_two, s]
  have hd : 2 * ((k + 2 : ℕ) : ℝ) = s k := rfl
  rw [scale, plus_split, plus_diff_odd hj, plus_diff_even,
    arch_harmonic (show 1 ≤ 2 * (k + 2) by omega), hn, hj', hd]
  field_simp <;> ring

end FrontierPrime.AU
end
