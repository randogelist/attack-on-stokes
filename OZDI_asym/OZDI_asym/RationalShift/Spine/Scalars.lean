import OZDI_asym.RationalShift.Spine.Polynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-! Evaluate ℚ(T) in the ring of germs, then take fractions only of the generated domain. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.RationalShift

open Cardinal

theorem denominator_unit (A : Set ℕ) (q : nonZeroDivisors (Polynomial ℚ)) :
    IsUnit (indexMap A q.val) := by
  have hn : q.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.property
  have hc : (MvPolynomial.C q.val : MvPolynomial Index (Polynomial ℚ)) ≠ 0 :=
    fun h => hn (MvPolynomial.C_eq_zero.mp h)
  have hu := test_unit A hc
  rw [MvPolynomial.aeval_C] at hu
  exact hu

/-- Rational functions act via evaluation at r away from their finite set of poles. -/
def rationalMap (A : Set ℕ) : RatFunc ℚ →+* ShiftGerm A :=
  IsLocalization.lift (S := RatFunc ℚ) (g := indexMap A) (denominator_unit A)

scoped instance rationalAlgebra (A : Set ℕ) : Algebra (RatFunc ℚ) (ShiftGerm A) :=
  (rationalMap A).toAlgebra

theorem rationalMap_poly (A : Set ℕ) (p : Polynomial ℚ) :
    rationalMap A (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) = indexMap A p :=
  IsLocalization.lift_eq (S := RatFunc ℚ) (g := indexMap A) (denominator_unit A) p

theorem rationalMap_X (A : Set ℕ) :
    algebraMap (RatFunc ℚ) (ShiftGerm A)
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) =
        toShiftGerm A (fun r => (r : ℂ)) :=
  (rationalMap_poly A Polynomial.X).trans (indexMap_X A)

theorem independent {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent (RatFunc ℚ) (jetGerm A) := by
  letI : IsScalarTower (Polynomial ℚ) (RatFunc ℚ) (ShiftGerm A) :=
    IsScalarTower.of_algebraMap_eq fun p => (rationalMap_poly A p).symm
  letI : Algebra.IsAlgebraic (Polynomial ℚ) (RatFunc ℚ) :=
    IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors (Polynomial ℚ))
  exact (polynomial_independent hA).extendScalars (RatFunc ℚ)

/-- This subalgebra, unlike the ambient ring of germs, is a domain on infinite A. -/
abbrev generated (A : Set ℕ) :=
  Algebra.adjoin (RatFunc ℚ) (Set.range (jetGerm A))

theorem generated_domain {A : Set ℕ} (hA : A.Infinite) :
    IsDomain (generated A) :=
  MulEquiv.isDomain (MvPolynomial Index (RatFunc ℚ))
    (independent hA).aevalEquiv.symm.toRingEquiv.toMulEquiv

/-- The rational function field in the actual shifted zeta germs. -/
abbrev generatedField (A : Set ℕ) := FractionRing (generated A)

theorem trdeg {A : Set ℕ} (hA : A.Infinite) :
    Algebra.trdeg (RatFunc ℚ) (generatedField A) = ℵ₀ := by
  letI : IsDomain (generated A) := generated_domain hA
  letI : Algebra.IsAlgebraic (generated A) (generatedField A) :=
    IsLocalization.isAlgebraic (generatedField A) (nonZeroDivisors (generated A))
  have hb := (independent hA).aevalEquiv.isTranscendenceBasis
    (IsTranscendenceBasis.mvPolynomial Index (RatFunc ℚ))
  have hf := hb.algebraMap_comp (A := generatedField A)
  exact hf.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_eq_aleph0 Index)

end Secondgen.Admission.OZDIAsym.RationalShift

end
