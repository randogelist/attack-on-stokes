import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational bounds from the double-angle formula on the first quadrant. -/

namespace SteklovOdd

theorem eighth_sines :
    (38268 / 100000 ≤ Real.sin (Real.pi / 8) ∧ Real.sin (Real.pi / 8) ≤ 38269 / 100000) ∧
    (70710 / 100000 ≤ Real.sin (Real.pi / 4) ∧ Real.sin (Real.pi / 4) ≤ 70711 / 100000) ∧
    (92387 / 100000 ≤ Real.sin (3 * Real.pi / 8) ∧ Real.sin (3 * Real.pi / 8) ≤ 92388 / 100000) := by
  have hl : 1414213 / 1000000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : Real.sqrt 2 ≤ 1414214 / 1000000 := by rw [Real.sqrt_le_iff]; norm_num
  have ha := Real.cos_two_mul_eq_one_sub (Real.pi / 8)
  have hb := Real.cos_two_mul_eq_one_sub (3 * Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at ha
  rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four] at hb
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht : 0 < Real.sin (3 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · by_contra! h
    linarith only [hu, ha, pow_le_pow_left₀ hs.le h.le 2]
  · by_contra! h
    linarith only [hl, ha, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 38269 / 100000) h.le 2]
  · rw [Real.sin_pi_div_four]
    constructor <;> linarith only [hl, hu]
  · by_contra! h
    linarith only [hl, hb, pow_le_pow_left₀ ht.le h.le 2]
  · by_contra! h
    linarith only [hu, hb, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 92388 / 100000) h.le 2]

end SteklovOdd
