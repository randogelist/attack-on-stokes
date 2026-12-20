import FRONTIER_PRIME.AxisUnit.Defs

/-! Linearity of the moment and the four evaluation points. -/
namespace FrontierPrime.AU
open MeasureTheory
set_option autoImplicit false

theorem read_mul (v : ℕ) (a : ℝ) (P : ℝ → ℝ) :
    readout v (fun t => a * P t) = a * readout v P := by
  unfold readout atHeight
  ring

theorem read_add (v : ℕ) (P Q : ℝ → ℝ) :
    readout v (fun t => P t + Q t) = readout v P + readout v Q := by
  unfold readout atHeight
  ring

theorem read_sub (v : ℕ) (P Q : ℝ → ℝ) :
    readout v (fun t => P t - Q t) = readout v P - readout v Q := by
  unfold readout atHeight
  ring

theorem moment_mul (k : ℕ) (a : ℝ) (P : ℝ → ℝ) :
    moment k (fun t => a * P t) = a * moment k P := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => by ring)

theorem moment_integrable (k : ℕ) {P : ℝ → ℝ} (hp : ContinuousOn P (Set.Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ => t^(2*k) * P t) volume 0 1 :=
  ((continuous_pow (2*k)).continuousOn.mul hp).intervalIntegrable_of_Icc zero_le_one

theorem moment_add (k : ℕ) {P Q : ℝ → ℝ}
    (hp : ContinuousOn P (Set.Icc 0 1)) (hq : ContinuousOn Q (Set.Icc 0 1)) :
    moment k (fun t => P t + Q t) = moment k P + moment k Q := by
  unfold moment
  simp only [mul_add]
  exact intervalIntegral.integral_add (moment_integrable k hp) (moment_integrable k hq)

theorem moment_sub (k : ℕ) {P Q : ℝ → ℝ}
    (hp : ContinuousOn P (Set.Icc 0 1)) (hq : ContinuousOn Q (Set.Icc 0 1)) :
    moment k (fun t => P t - Q t) = moment k P - moment k Q := by
  unfold moment
  simp only [mul_sub]
  exact intervalIntegral.integral_sub (moment_integrable k hp) (moment_integrable k hq)

end FrontierPrime.AU
