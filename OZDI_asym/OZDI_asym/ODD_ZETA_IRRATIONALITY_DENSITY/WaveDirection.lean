import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.SineRows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
# A perturbation fixing one site and preserving both odd rows

The two cosine waves have a rational ratio at each coordinate. Their
linear combination vanishes exactly at the prescribed site k.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

def direction (k j : ℕ) : ℝ :=
  wave (4 * Real.pi) j - (2 : ℝ) ^ (2 * k + 2) * wave (2 * Real.pi) j

theorem direction_factor (k j : ℕ) :
    direction k j =
      ((2 : ℝ) ^ (2 * j + 2) - 2 ^ (2 * k + 2)) * wave (2 * Real.pi) j := by
  unfold direction wave
  rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring,
    mul_pow (2 : ℝ) (2 * Real.pi) (2 * j + 2)]
  ring

theorem direction_zero (k : ℕ) : direction k k = 0 := by
  rw [direction_factor, sub_self, zero_mul]

theorem wave_pi_ne (j : ℕ) : wave (2 * Real.pi) j ≠ 0 := by
  unfold wave
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ Real.two_pi_pos.ne'))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private theorem direction_factor_ne {k j : ℕ} (hj : j ≠ k) :
    (2 : ℝ) ^ (2 * j + 2) - 2 ^ (2 * k + 2) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hn : 2 * j + 2 = 2 * k + 2 :=
    (pow_right_strictMono₀ (one_lt_two : (1 : ℝ) < 2)).injective he
  exact hj (by omega)

theorem direction_ne {k j : ℕ} (hj : j ≠ k) : direction k j ≠ 0 := by
  rw [direction_factor]
  exact mul_ne_zero (direction_factor_ne hj) (wave_pi_ne j)

theorem direction_ratio (k j : ℕ) (hj : j ≠ k) :
    ∃ q : ℚ, wave (2 * Real.pi) j = (q : ℝ) * direction k j := by
  refine ⟨((2 : ℚ) ^ (2 * j + 2) - 2 ^ (2 * k + 2))⁻¹, ?_⟩
  rw [direction_factor]
  simp only [Rat.cast_inv, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat]
  exact (inv_mul_cancel_left₀ (direction_factor_ne hj) _).symm

theorem pi_row (m : ℕ) (t : ℝ) (ht : t = 1 / 2 ∨ t = 1) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * m + 1) : ℝ) * t ^ (2 * j + 2) * wave (2 * Real.pi) j) 0 := by
  apply wave_row
  rcases ht with rfl | rfl
  · rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
  · rw [mul_one, Real.sin_two_pi]

theorem direction_row (k m : ℕ) (t : ℝ) (ht : t = 1 / 2 ∨ t = 1) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * m + 1) : ℝ) * t ^ (2 * j + 2) * direction k j) 0 := by
  have h : Real.sin (4 * Real.pi * t) = 0 := by
    rcases ht with rfl | rfl
    · rw [show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
    · rw [mul_one, show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_two_pi]
  have hs := (wave_row m (4 * Real.pi) t h).sub
    ((pi_row m t ht).mul_left ((2 : ℝ) ^ (2 * k + 2)))
  rw [mul_zero, sub_zero] at hs
  apply hs.congr_fun
  intro j
  unfold direction
  ring

#print axioms direction_zero
#print axioms wave_pi_ne
#print axioms direction_ne
#print axioms direction_ratio
#print axioms pi_row
#print axioms direction_row

end Secondgen.Admission.Anchored

end
