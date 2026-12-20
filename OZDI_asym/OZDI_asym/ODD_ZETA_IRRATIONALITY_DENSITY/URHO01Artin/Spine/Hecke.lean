import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# O01. Normalize the two pole factors in the Dedekind completion

HeckeData supplies the classical entire completion with one distinguished
real gamma factor. A complex place also supplies such a factor after the
usual split into two real factors. Only the identity on Re s > 1 is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O01

open NumberField WX02.ClassTest

/-- The remaining shifts follow the distinguished unshifted factor.
The scale uses the project's centered exponential convention. -/
structure HeckeData (K : Type) [Field K] [NumberField K] where
  gamma : GammaData
  shifts : ∀ i, 0 ≤ (gamma.shift i).re
  value : ℂ → ℂ
  entire : Differentiable ℂ value
  right : ∀ s : ℂ, 1 < s.re →
    value s = s * (s - 1) * exponential gamma s * Complex.Gammaℝ s *
      gammaProd gamma s * dedekindZeta K s
  equation : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ, value (1 - star s) = ε * star (value s)

namespace HeckeData

def absorbZero (A : GammaData) : GammaData where
  polynomial := A.polynomial
  scale := A.scale
  degree := A.degree + 1
  shift := Fin.cons (α := fun _ : Fin (A.degree + 1) => ℂ) (2 : ℂ) A.shift

theorem absorbZero_shifts (A : GammaData) (h : ∀ i, 0 ≤ (A.shift i).re) :
    ∀ i, 0 ≤ ((absorbZero A).shift i).re := by
  intro i
  change 0 ≤ (Fin.cons (α := fun _ : Fin (A.degree + 1) => ℂ) (2 : ℂ) A.shift i).re
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num
  · simpa only [Fin.cons_succ] using h j

theorem gamma_absorbZero (A : GammaData) (s : ℂ) (hs : s ≠ 0) :
    gammaProd (absorbZero A) s =
      (Complex.Gammaℝ s * s / 2 / (Real.pi : ℂ)) * gammaProd A s := by
  change (∏ i : Fin (A.degree + 1), Complex.Gammaℝ (s + Fin.cons (α := fun _ : Fin (A.degree + 1) => ℂ) (2 : ℂ) A.shift i)) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Complex.Gammaℝ_add_two hs, gammaProd]

variable {K : Type} [Field K] [NumberField K]

def normalized (d : HeckeData K) (s : ℂ) : ℂ :=
  d.value s / 2 / (Real.pi : ℂ)

theorem normalized_entire (d : HeckeData K) : Differentiable ℂ d.normalized :=
  (d.entire.div_const (2 : ℂ)).div_const (Real.pi : ℂ)

theorem normalized_right (d : HeckeData K) (s : ℂ) (hs : 1 < s.re) :
    d.normalized s = (s - 1) * exponential (absorbZero d.gamma) s *
      gammaProd (absorbZero d.gamma) s * dedekindZeta K s := by
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  rw [normalized, d.right s hs, gamma_absorbZero d.gamma s h0]
  have he : exponential (absorbZero d.gamma) s = exponential d.gamma s := rfl
  rw [he]
  simp only [div_eq_mul_inv]
  ring

theorem normalized_equation (d : HeckeData K) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ,
      d.normalized (1 - star s) = ε * star (d.normalized s) := by
  obtain ⟨ε, hε, eqn⟩ := d.equation
  refine ⟨ε, hε, fun s => ?_⟩
  rw [normalized, normalized, eqn s]
  simp only [Complex.star_def, map_div₀, map_ofNat, Complex.conj_ofReal]
  ring

/-- Division by 2π is a real rescaling, so the phase is preserved. -/
def toField (d : HeckeData K) : Infrastructure.FieldCompletion K where
  gamma := absorbZero d.gamma
  shifts := absorbZero_shifts d.gamma d.shifts
  value := d.normalized
  entire := d.normalized_entire
  right := d.normalized_right
  equation := d.normalized_equation

end HeckeData

#print axioms HeckeData.absorbZero_shifts
#print axioms HeckeData.gamma_absorbZero
#print axioms HeckeData.normalized_entire
#print axioms HeckeData.normalized_right
#print axioms HeckeData.normalized_equation
#print axioms HeckeData.toField

end Secondgen.Admission.OddURH.O01

end
