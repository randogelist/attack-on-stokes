import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A strict sine gap and the resulting defect comparison at three fifths. -/

namespace SteklovOdd

theorem fifth_sine_gap : 3 * Real.pi / 5 < 2 * Real.sin (2 * Real.pi / 5) := by
  have hp : Real.pi < 315 / 100 := Real.pi_lt_d2.trans_eq (by norm_num)
  have hsq := pow_le_pow_left₀
    (show 0 ≤ Real.pi / 10 by linarith only [Real.pi_pos])
    (show Real.pi / 10 ≤ 315 / 1000 by linarith only [hp]) 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 10)
  rw [show 2 * Real.pi / 5 = Real.pi / 2 - Real.pi / 10 by ring, Real.sin_pi_div_two_sub]
  linarith only [hp, hsq, hc]

theorem fifth_defect :
    3 * ((2 / 3) * (3 * Real.pi / 5) - Real.sin ((2 / 3) * (3 * Real.pi / 5))) ≤
      3 * Real.pi / 5 - Real.sin (3 * Real.pi / 5) := by
  have hs : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
    rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub]
  rw [show (2 / 3) * (3 * Real.pi / 5) = 2 * Real.pi / 5 by ring, hs]
  linarith only [fifth_sine_gap]

end SteklovOdd
