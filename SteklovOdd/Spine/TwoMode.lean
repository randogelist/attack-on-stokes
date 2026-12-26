import Spine.MatrixCurvature
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact two-mode tests on the first and third cosine. -/

namespace SteklovOdd

/-- Squared mass on the two arcs of the trace a cos(x) + b cos(3x). -/
noncomputable def pairMass (t a b : ℝ) : ℝ :=
  (Real.pi * t + Real.sin (Real.pi * t)) * a ^ 2 +
    2 * (Real.sin (Real.pi * t) + Real.sin (2 * (Real.pi * t)) / 2) * a * b +
    (Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3) * b ^ 2

theorem pairMass_alt (t a b : ℝ) :
    pairMass t a b =
      (Real.pi * t + Real.sin (Real.pi * t)) * a ^ 2 +
        2 * (Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t))) * a * b +
        (Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3) * b ^ 2 := by
  rw [pairMass, Real.sin_two_mul]
  ring

theorem twoMode_mass (t : ℝ) (v : Fin 2 → ℝ) :
    matrixMass t v = pairMass t (v 0) (v 1) := by
  have h₀ : windowMoment t 0 = Real.pi * t := by rw [windowMoment, if_pos rfl]
  have h₁ : windowMoment t 2 = Real.sin (Real.pi * t) := by
    rw [windowMoment, if_neg two_ne_zero,
      show 2 * (Real.pi * t / 2) = Real.pi * t by ring]
    ring
  have hn : windowMoment t (-2) = Real.sin (Real.pi * t) := by
    rw [windowMoment, if_neg (neg_ne_zero.mpr two_ne_zero),
      show -2 * (Real.pi * t / 2) = -(Real.pi * t) by ring, Real.sin_neg]
    ring
  have h₂ : windowMoment t 4 = Real.sin (2 * (Real.pi * t)) / 2 := by
    rw [windowMoment, if_neg (by norm_num : (4 : ℝ) ≠ 0),
      show 4 * (Real.pi * t / 2) = 2 * (Real.pi * t) by ring]
    ring
  have h₃ : windowMoment t 6 = Real.sin (3 * (Real.pi * t)) / 3 := by
    rw [windowMoment, if_neg (by norm_num : (6 : ℝ) ≠ 0),
      show 6 * (Real.pi * t / 2) = 3 * (Real.pi * t) by ring]
    ring
  simp only [matrixMass, Fin.sum_univ_two, Fin.val_zero, show (1 : Fin 2).val = 1 by rfl]
  norm_num [bandEntry]
  rw [h₀, h₁, hn, h₂, h₃, pairMass]
  ring

theorem twoMode_energy (v : Fin 2 → ℝ) :
    matrixEnergy v = Real.pi * ((v 0) ^ 2 + 3 * (v 1) ^ 2) := by
  simp only [matrixEnergy, Fin.sum_univ_two, Fin.val_zero, show (1 : Fin 2).val = 1 by rfl,
    Nat.cast_zero, Nat.cast_one]
  ring

/-- Every pair gives an unconditional lower bound on the full profile. -/
theorem twoMode_lower {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (a b : ℝ) :
    pairMass t a b / (Real.pi * (a ^ 2 + 3 * b ^ 2)) ≤ oddCosRecip t := by
  let v : Fin 2 → ℝ := ![a, b]
  have h := (matrixRatio_le_matrixProfile ht v).trans (matrixProfile_le_recip 2 ht)
  rw [matrixRatio, twoMode_mass, twoMode_energy] at h
  exact h

end SteklovOdd
