import AHVRCharacterAmplitude
import Main
import RiemannHypothesis.Xi.UnconditionalLagariasEquivalence
import AHVRCharacterPrimitiveZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Arithmetic completion and its real horizontal amplitude for a primitive
Dirichlet character. The conductor factor makes the nonprincipal functional
equation symmetric. The primitive principal branch is the entire Riemann xi. -/

noncomputable section

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

/-- The nonprincipal functional equation after conductor normalization. -/
theorem completion_one_sub_nonprincipal {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (s : ℂ) :
    completion χ (1 - s) = χ.rootNumber * completion χ⁻¹ s := by
  classical
  have hinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hpow : (N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2) =
      (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (NeZero.ne (N : ℂ))]
    congr 1 <;> ring
  simp only [completion, if_neg hχ, if_neg hinv, hprim.completedLFunction_one_sub]
  calc
    _ = ((N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2)) *
        (χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring
    _ = _ := by rw [hpow]; ring

/-- Compact GRH gives nonvanishing of the selected entire function throughout
the right half-plane, including the regularized principal value at s = 1. -/
theorem completion_ne_zero_right (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) : completion χ s ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · simpa only [completion, if_pos hχ] using
      ((OverflowResidueRH.riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional.mp
        _root_.riemannHypothesis) s hs).1
  · simp only [completion, if_neg hχ]
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (N : ℂ)))) ?_
    intro hz
    apply _root_.LFunction_ne_zero_of_half_lt_re N χ s hs (.inl hχ)
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0),
      hz, zero_div]

private theorem point_right (τ : ℝ) {a : ℝ} (ha : 0 < a) : (1 / 2 : ℝ) < (point τ a).re := by
  change 1 / 2 < 1 / 2 + a
  linarith

theorem amplitude_pos (χ : DirichletCharacter ℂ N) (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < amplitude χ τ a :=
  div_pos (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ ha)))
    (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ zero_lt_one)))

@[simp] theorem amplitude_one (χ : DirichletCharacter ℂ N) (τ : ℝ) :
    amplitude χ τ 1 = 1 :=
  div_self (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ zero_lt_one))).ne'

/-- The horizontal derivative of the normalized squared modulus is its actual
arithmetic logarithmic response times the amplitude. -/
theorem amplitude_hasDerivAt (χ : DirichletCharacter ℂ N) (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (amplitude χ τ)
      (2 * (deriv (completion χ) (point τ a) / completion χ (point τ a)).re *
        amplitude χ τ a) a :=
  amplitude_hasDerivAt_of_ne_zero χ τ (amplitude_pos χ τ ha).ne'

end AHVR.Character
