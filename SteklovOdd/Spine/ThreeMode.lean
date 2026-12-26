import Spine.TwoMode

/-! Three-mode tests on the first, third and fifth cosine. -/

namespace SteklovOdd

/-- Two-arc mass after adding c cos(5x) to the two-mode trial. -/
noncomputable def tripleMass (t a b c : ℝ) : ℝ :=
  pairMass t a b +
    2 * (Real.sin (2 * (Real.pi * t)) / 2 + Real.sin (3 * (Real.pi * t)) / 3) * a * c +
    2 * (Real.sin (Real.pi * t) + Real.sin (4 * (Real.pi * t)) / 4) * b * c +
    (Real.pi * t + Real.sin (5 * (Real.pi * t)) / 5) * c ^ 2

theorem bandEntry_symm (t : ℝ) (i j : ℕ) : bandEntry t i j = bandEntry t j i := by
  rw [← integral_bandEntry, ← integral_bandEntry]
  simp only [mul_comm]

private theorem threeMode_split (t : ℝ) (v : Fin 3 → ℝ) :
    matrixMass t v = pairMass t (v 0) (v 1) +
      2 * bandEntry t 2 0 * v 0 * v 2 +
      2 * bandEntry t 2 1 * v 1 * v 2 + bandEntry t 2 2 * (v 2) ^ 2 := by
  let w : Fin 2 → ℝ := ![v 0, v 1]
  have hw : matrixMass t w = pairMass t (v 0) (v 1) := twoMode_mass t w
  rw [← hw]
  simp only [matrixMass, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero,
    show (1 : Fin 2).val = 1 by rfl, show (1 : Fin 3).val = 1 by rfl,
    show (2 : Fin 3).val = 2 by rfl, show w 0 = v 0 by rfl, show w 1 = v 1 by rfl]
  rw [bandEntry_symm t 0 2, bandEntry_symm t 1 2]
  ring

theorem threeMode_mass (t : ℝ) (v : Fin 3 → ℝ) :
    matrixMass t v = tripleMass t (v 0) (v 1) (v 2) := by
  have h₀ : windowMoment t 0 = Real.pi * t := by rw [windowMoment, if_pos rfl]
  have h (w : ℝ) (hw : w ≠ 0) :
      windowMoment t w = Real.sin (w / 2 * (Real.pi * t)) / (w / 2) := by
    rw [windowMoment, if_neg hw, show w * (Real.pi * t / 2) = w / 2 * (Real.pi * t) by ring,
      div_div_eq_mul_div] <;> ring
  rw [threeMode_split, tripleMass]
  norm_num [bandEntry]
  rw [h₀, h 2 two_ne_zero, h 4 (by norm_num), h 6 (by norm_num),
    h 8 (by norm_num), h 10 (by norm_num)]
  norm_num [one_mul, div_one] <;> ring

theorem threeMode_energy (v : Fin 3 → ℝ) :
    matrixEnergy v = Real.pi * ((v 0) ^ 2 + 3 * (v 1) ^ 2 + 5 * (v 2) ^ 2) := by
  simp only [matrixEnergy, Fin.sum_univ_three, Fin.val_zero,
    show (1 : Fin 3).val = 1 by rfl, show (2 : Fin 3).val = 2 by rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem threeMode_lower {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (a b c : ℝ) :
    tripleMass t a b c / (Real.pi * (a ^ 2 + 3 * b ^ 2 + 5 * c ^ 2)) ≤ oddCosRecip t := by
  let v : Fin 3 → ℝ := ![a, b, c]
  have h := (matrixRatio_le_matrixProfile ht v).trans (matrixProfile_le_recip 3 ht)
  rw [matrixRatio, threeMode_mass, threeMode_energy] at h
  exact h

end SteklovOdd
