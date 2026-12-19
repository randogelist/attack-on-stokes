import OZDI_asym.ZETA_FRONTIER.Spine.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-! Rational functions act by evaluation away from the finite set of poles. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.ZetaFrontier

open Filter

theorem denominator_unit (q : nonZeroDivisors (Polynomial ℂ)) :
    IsUnit (polyMap q.val) := by
  have hn : q.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.property
  have hle : rightFilter ≤ cofinite :=
    (comap_mono atTop_le_cofinite).trans (comap_cofinite_le Complex.re)
  have he : ∀ᶠ s in rightFilter, Polynomial.eval s q.val ≠ 0 :=
    (Polynomial.finite_setOfPred_isRoot hn).eventually_cofinite_notMem.filter_mono hle
  let f : ℂ → ℂ := fun s => Polynomial.eval s q.val
  have hm : toGerm f * toGerm (fun s => (f s)⁻¹) = 1 := by
    rw [← map_mul, ← map_one toGerm]
    change (↑(f * (fun s => (f s)⁻¹)) : RightGerm) = (↑(1 : ℂ → ℂ) : RightGerm)
    apply Germ.coe_eq.mpr
    filter_upwards [he] with s hs
    change Polynomial.eval s q.val * (Polynomial.eval s q.val)⁻¹ = 1
    exact mul_inv_cancel₀ hs
  change IsUnit (toGerm f)
  exact ⟨⟨toGerm f, toGerm (fun s => (f s)⁻¹), hm, (mul_comm _ _).trans hm⟩, rfl⟩

def rationalMap : RatFunc ℂ →+* RightGerm :=
  IsLocalization.lift (S := RatFunc ℂ) (g := polyMap) denominator_unit

scoped instance rationalAlgebra : Algebra (RatFunc ℂ) RightGerm :=
  rationalMap.toAlgebra

theorem rationalMap_poly (p : Polynomial ℂ) :
    rationalMap (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = polyMap p :=
  IsLocalization.lift_eq (S := RatFunc ℂ) (g := polyMap) denominator_unit p

/-- The coefficient indeterminate acts as the complex variable itself. -/
theorem rationalMap_X :
    algebraMap (RatFunc ℂ) RightGerm
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) = toGerm (fun s => s) :=
  (rationalMap_poly Polynomial.X).trans polyMap_X

theorem independent : AlgebraicIndependent (RatFunc ℂ) jets := by
  letI : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) RightGerm :=
    IsScalarTower.of_algebraMap_eq fun p => (rationalMap_poly p).symm
  letI : Algebra.IsAlgebraic (Polynomial ℂ) (RatFunc ℂ) :=
    IsLocalization.isAlgebraic (RatFunc ℂ) (nonZeroDivisors (Polynomial ℂ))
  exact polynomial_independent.extendScalars (RatFunc ℂ)

end Secondgen.Admission.OZDIAsym.ZetaFrontier

end
