import AHVRCharacterCompletion
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

def point (τ a : ℝ) : ℂ := ⟨1 / 2 + a, τ⟩

def amplitude (χ : DirichletCharacter ℂ N) (τ a : ℝ) : ℝ :=
  Complex.normSq (completion χ (point τ a)) /
    Complex.normSq (completion χ (point τ 1))

private theorem point_eq_add (τ a : ℝ) :
    point τ a = (⟨1 / 2, τ⟩ : ℂ) + (a : ℂ) := by
  apply Complex.ext <;> simp [point]

/-- The horizontal derivative of the normalized squared modulus is its actual
arithmetic logarithmic response times the amplitude. -/
theorem amplitude_hasDerivAt_of_ne_zero (χ : DirichletCharacter ℂ N) (τ : ℝ) {a : ℝ} 
    (hamp : amplitude χ τ a ≠ 0) :
    HasDerivAt (amplitude χ τ)
      (2 * (deriv (completion χ) (point τ a) / completion χ (point τ a)).re *
        amplitude χ τ a) a := by
  let f := completion χ
  let d := deriv f (point τ a)
  let z := f (point τ a)
  let D := Complex.normSq (f (point τ 1))
  have hd : HasDerivAt (fun t : ℝ => f (point τ t)) d a := by
    have shift : HasDerivAt (fun w : ℂ => (⟨1 / 2, τ⟩ : ℂ) + w) 1 (a : ℂ) :=
      (hasDerivAt_id (a : ℂ)).const_add _
    have fc := ((completion_differentiable χ)
      ((⟨1 / 2, τ⟩ : ℂ) + (a : ℂ))).hasDerivAt.comp (a : ℂ) shift
    simpa only [d, f, point_eq_add, Function.comp_apply, mul_one, one_mul] using fc.comp_ofReal
  have hre : HasDerivAt (fun t : ℝ => (f (point τ t)).re) d.re a :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hd
  have him : HasDerivAt (fun t : ℝ => (f (point τ t)).im) d.im a :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hd
  have cal : HasDerivAt (amplitude χ τ)
      ((d.re * z.re + z.re * d.re + (d.im * z.im + z.im * d.im)) / D) a :=
    ((hre.mul hre).add (him.mul him)).div_const D
  change Complex.normSq z / D ≠ 0 at hamp
  have hz : Complex.normSq z ≠ 0 := left_ne_zero_of_mul (by
    simpa only [div_eq_mul_inv] using hamp)
  have hD : D ≠ 0 := by
    intro hzero
    exact hamp (show Complex.normSq z / D = 0 by rw [hzero, div_zero])
  apply cal.congr_deriv
  change _ = 2 * (d / z).re * (Complex.normSq z / D)
  rw [Complex.div_re]
  field_simp [hz, hD] <;> ring

end AHVR.Character
