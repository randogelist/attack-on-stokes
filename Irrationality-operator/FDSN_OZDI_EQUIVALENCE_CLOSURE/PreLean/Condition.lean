import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import OZDI.Spine.Receiver

/-!
# FDSN_OZDI_EQUIVALENCE_CLOSURE — faithful specialization contract

FDSP2 proves faithful realization from arithmetic functions to
right-half-plane analytic germs. It does NOT automatically prove
faithful evaluation of those germs at a finite point.

The conditional equivalence has three separate components:
1. relative-base transfer from the actual FDSN coefficient field to
   rational algebraic independence of the selected germ family;
2. polynomial-relation reflection from the selected germs to the
   numerical values;
3. exact identification of the numerical family with OZDI.jet.

No injective embedding of the whole germ field into ℂ is asserted.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

universe u

variable {ι : Type u}
variable (K : Type*) [Field K] [Algebra ℚ K]
variable (B : Type*) [Field B] [Algebra ℚ B] [Algebra B K]
  [IsScalarTower ℚ B K]
variable (f : ι → K)
variable (x : ι → ℂ)

/-- Actual FDSN relative algebraic-independence endpoint. -/
def FDSNEndpoint : Prop :=
  AlgebraicIndependent B f

/-- Rational algebraic independence of the selected analytic germs. -/
def RationalGermEndpoint : Prop :=
  AlgebraicIndependent ℚ f

/-- Numerical algebraic independence of the selected values. -/
def NumericalEndpoint : Prop :=
  AlgebraicIndependent ℚ x

/-- Exact relative-to-rational base-change statement required to
compare the FDSN coefficient-field endpoint with rational germ
independence. It is not inferred merely from the word "algebraic". -/
def RelativeBaseChange : Prop :=
  FDSNEndpoint K B f ↔ RationalGermEndpoint K B f

/-- Every rational polynomial relation among the selected germs
continues to a relation among the numerical specializations. -/
def AnalyticRelationDescent : Prop :=
  ∀ P : MvPolynomial ι ℚ, aeval f P = 0 → aeval x P = 0

/-- Every rational polynomial relation at the numerical point lifts
to a relation of the selected analytic germs. This is the difficult
no-exceptional-specialization direction. -/
def NoExceptionalSpecialization : Prop :=
  ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval f P = 0

/-- Equality of the rational polynomial-relation ideals. -/
def PolynomialRelationReflection : Prop :=
  AnalyticRelationDescent K f x ∧ NoExceptionalSpecialization K f x

/-- Exact index identification with the canonical odd-zeta derivative
family used by OZDI. -/
def NumericalFamilyIdentification : Prop :=
  ∃ e : ι ≃ (ℕ × ℕ), ∀ i, x i = OZDI.jet (e i)

/-- Full CX condition for the desired conditional equivalence. -/
def FDSN_OZDI_FAITHFUL_SPECIALIZATION : Prop :=
  RelativeBaseChange K B f ∧
  PolynomialRelationReflection K f x ∧
  NumericalFamilyIdentification x

/-- Relation reflection transfers rational algebraic independence
between the selected germ family and its numerical specialization. -/
theorem rationalGerm_iff_numerical :
    RationalGermEndpoint K B f ↔ NumericalEndpoint x := by
  rw [RationalGermEndpoint, NumericalEndpoint, algebraicIndependent_iff]
  constructor
  · intro h P hP
    exact h P (PolynomialRelationReflection.1 (AnalyticRelationDescent K f x)
      (NoExceptionalSpecialization K f x) P hP)
  · intro h P hP
    exact h P (PolynomialRelationReflection.2 (AnalyticRelationDescent K f x)
      (NoExceptionalSpecialization K f x) P hP)

/-- Under the exact base-change and relation-reflection inputs,
the FDSN relative endpoint is equivalent to numerical independence. -/
theorem fdsnEndpoint_iff_numerical
    (hBase : RelativeBaseChange K B f)
    (hReflect : PolynomialRelationReflection K f x) :
    FDSNEndpoint K B f ↔ NumericalEndpoint x := by
  exact hBase.trans (rationalGerm_iff_numerical K B f x hReflect)

/-- Numerical family indexing transports algebraic independence
to the canonical OZDI jet family. -/
theorem numericalEndpoint_iff_OZDI
    (hID : NumericalFamilyIdentification ι x) :
    NumericalEndpoint x ↔ OZDI.Statement := by
  obtain ⟨e, he⟩ := hID
  constructor
  · intro hx
    have hx' : AlgebraicIndependent ℚ (fun j : ℕ × ℕ => x (e.symm j)) :=
      hx.comp e.symm e.symm.injective
    have hEq : (fun j : ℕ × ℕ => x (e.symm j)) = OZDI.jet := by
      funext j
      rw [he, e.apply_symm_apply]
    exact hEq ▸ hx'
  · intro hO
    have hO' : AlgebraicIndependent ℚ (fun i : ι => OZDI.jet (e i)) :=
      hO.comp e e.injective
    have hEq : x = fun i : ι => OZDI.jet (e i) := by
      funext i
      exact he i
    exact hEq ▸ hO'

/-- The conditional FDSN-to-OZDI equivalence. -/
theorem fdsnEndpoint_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x) :
    FDSNEndpoint K B f ↔ OZDI.Statement :=
  (fdsnEndpoint_iff_numerical K B f x hCX.1 hCX.2.1).trans
    (numericalEndpoint_iff_OZDI ι x hCX.2.2)

end FDSNOZDIFaithfulSpecialization
