import AHVRCharacterCompletion
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

def point (τ a : ℝ) : ℂ := ⟨1 / 2 + a, τ⟩

def amplitude (χ : DirichletCharacter ℂ N) (τ a : ℝ) : ℝ :=
  Complex.normSq (completion χ (point τ a)) /
    Complex.normSq (completion χ (point τ 1))

theorem completion_ne_zero_of_amplitude_pos {χ : DirichletCharacter ℂ N} {s : ℂ}
    (h : 0 < amplitude χ s.im (s.re - 1 / 2)) : completion χ s ≠ 0 := by
  intro hz
  have he : point s.im (s.re - 1 / 2) = s :=
    Complex.ext (by change 1 / 2 + (s.re - 1 / 2) = s.re; ring) rfl
  simpa only [amplitude, he, hz, Complex.normSq_zero, zero_div, lt_irrefl] using h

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
  obtain ⟨hz, hD⟩ := div_ne_zero_iff.mp (show Complex.normSq z / D ≠ 0 from hamp)
  have cal : HasDerivAt (amplitude χ τ) (2 * inner ℝ z d / D) a := by
    change HasDerivAt (fun t => Complex.normSq (f (point τ t)) / D) _ a
    simpa only [Complex.normSq_eq_norm_sq] using hd.norm_sq.div_const D
  apply cal.congr_deriv
  change _ = 2 * (d / z).re * (Complex.normSq z / D)
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.div_re]
  field_simp [hz, hD] <;> ring

end AHVR.Character
