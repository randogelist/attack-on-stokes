import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import OZDI.Spine.Receiver

/-!
# FDSN_OZDI_EQUIVALENCE_CLOSURE — faithful point-specialization contract

FDSP2 proves faithful realization from convergent arithmetic
functions to right-half-plane analytic germs. It does NOT
automatically prove faithful evaluation of those germs at a finite
point.

This file concerns only rational algebraic independence of the
selected analytic germs. The stronger FDSN relative endpoint over
coefficientField is a distinct fraction-field endpoint.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

universe u

variable {ι : Type u}
variable (K : Type*) [CommRing K] [Algebra ℚ K]
variable (f : ι → K)
variable (x : ι → ℂ)

/-- Rational algebraic independence of the selected analytic germs. -/
def RationalGermEndpoint : Prop :=
  AlgebraicIndependent ℚ f

/-- Numerical algebraic independence of the selected values. -/
def NumericalEndpoint : Prop :=
  AlgebraicIndependent ℚ x

/-- Every rational polynomial relation among the selected germs
continues to a relation among the numerical specializations. -/
def AnalyticRelationDescent
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (f : ι → K) (x : ι → ℂ) : Prop :=
  ∀ P : MvPolynomial ι ℚ,
    MvPolynomial.aeval f P = 0 → MvPolynomial.aeval x P = 0

/-- Every rational polynomial relation at the numerical point lifts
to a relation of the selected analytic germs. -/
def NoExceptionalSpecialization
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (f : ι → K) (x : ι → ℂ) : Prop :=
  ∀ P : MvPolynomial ι ℚ,
    MvPolynomial.aeval x P = 0 → MvPolynomial.aeval f P = 0

/-- Equality of the rational polynomial-relation ideals. -/
def PolynomialRelationReflection
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (f : ι → K) (x : ι → ℂ) : Prop :=
  AnalyticRelationDescent K f x ∧ NoExceptionalSpecialization K f x

/-- Exact index identification with the canonical odd-zeta derivative
family used by OZDI. -/
def NumericalFamilyIdentification (x : ι → ℂ) : Prop :=
  ∃ e : ι ≃ (ℕ × ℕ), ∀ i, x i = OZDI.jet (e i)

/-- The numerical faithful-specialization CX. FDSP2's arithmetic-
function-to-germ faithfulness is a separate theorem. -/
def FDSN_OZDI_FAITHFUL_SPECIALIZATION : Prop :=
  PolynomialRelationReflection K f x ∧ NumericalFamilyIdentification x

/-- Relation reflection transfers rational algebraic independence
between the selected germ family and its numerical specialization. -/
theorem rationalGerm_iff_numerical
    (hReflect : PolynomialRelationReflection K f x) :
    RationalGermEndpoint K f ↔ NumericalEndpoint x := by
  rcases hReflect with ⟨hDown, hUp⟩
  change AlgebraicIndependent ℚ f ↔ AlgebraicIndependent ℚ x
  constructor
  · intro hGerm
    apply algebraicIndependent_iff.mpr
    intro P hPoint
    have hGermRel : MvPolynomial.aeval f P = 0 := hUp P hPoint
    have hPzero : P = 0 := hGerm.eq_zero_of_aeval_eq_zero P hGermRel
    simp [hPzero]
  · intro hPoint
    apply algebraicIndependent_iff.mpr
    intro P hGermRel
    have hPointRel : MvPolynomial.aeval x P = 0 := hDown P hGermRel
    have hPzero : P = 0 := hPoint.eq_zero_of_aeval_eq_zero P hPointRel
    simp [hPzero]

/-- Once FDSP2 has supplied germ algebraic independence, the
no-exceptional-specialization condition is equivalent to numerical
algebraic independence itself. -/
theorem noExceptionalSpecialization_iff_numerical
    (hGerm : RationalGermEndpoint K f) :
    NoExceptionalSpecialization K f x ↔ NumericalEndpoint x := by
  change (∀ P : MvPolynomial ι ℚ,
      MvPolynomial.aeval x P = 0 → MvPolynomial.aeval f P = 0) ↔
    AlgebraicIndependent ℚ x
  constructor
  · intro hNo
    apply algebraicIndependent_iff.mpr
    intro P hPoint
    have hGermRel : MvPolynomial.aeval f P = 0 := hNo P hPoint
    have hPzero : P = 0 := hGerm.eq_zero_of_aeval_eq_zero P hGermRel
    simp [hPzero]
  · intro hPoint
    intro P hPointRel
    have hPzero : P = 0 := hPoint.eq_zero_of_aeval_eq_zero P hPointRel
    simp [hPzero]

/-- Numerical family indexing transports algebraic independence
to the canonical OZDI jet family. -/
theorem numericalEndpoint_iff_OZDI
    (hID : NumericalFamilyIdentification x) :
    NumericalEndpoint x ↔ OZDI.Statement := by
  obtain ⟨e, he⟩ := hID
  change AlgebraicIndependent ℚ x ↔ AlgebraicIndependent ℚ OZDI.jet
  constructor
  · intro hx
    have hx' : AlgebraicIndependent ℚ (fun j : ℕ × ℕ => x (e.symm j)) :=
      hx.comp e.symm e.symm.injective
    have hEq : (fun j : ℕ × ℕ => x (e.symm j)) = OZDI.jet := by
      funext j
      simpa using he (e.symm j)
    rw [hEq] at hx'
    exact hx'
  · intro hO
    have hO' : AlgebraicIndependent ℚ (fun i : ι => OZDI.jet (e i)) :=
      hO.comp e e.injective
    have hEq : x = fun i : ι => OZDI.jet (e i) := by
      funext i
      exact he i
    rw [← hEq] at hO'
    exact hO'

/-- The rational FDSN germ shadow is conditionally equivalent to
numerical OZDI. -/
theorem rationalGerm_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    RationalGermEndpoint K f ↔ OZDI.Statement :=
  (rationalGerm_iff_numerical K f x hCX.1).trans
    (numericalEndpoint_iff_OZDI x hCX.2)

end FDSNOZDIFaithfulSpecialization
