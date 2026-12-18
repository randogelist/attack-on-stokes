import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# FDSN_OZDI_EQUIVALENCE_CLOSURE — conditional specialization contract

The intended equivalence compares:
- FDSN relative algebraic independence of a selected germ family f
  over its coefficient field B;
- numerical algebraic independence of its specialized values x over ℚ.

The condition is split into two mathematically distinct transfers:
1. coefficient-base descent from relative independence over B to
   independence over ℚ for the same germ family;
2. polynomial-relation reflection from the germ family to the
   numerical family.

No injective field hom from the whole germ fraction field into ℂ is
assumed. Point evaluation is not injective on germs.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

universe u

variable {ι : Type u}
variable (K : Type*) [Field K] [Algebra ℚ K]
variable (B : IntermediateField ℚ K)
variable (f : ι → K)
variable (x : ι → ℂ)

/-- FDSN's relative algebraic-independence endpoint over its
coefficient field B. -/
def FDSNEndpoint : Prop :=
  AlgebraicIndependent B f

/-- Rational algebraic independence of the selected germ family. -/
def RationalGermEndpoint : Prop :=
  AlgebraicIndependent ℚ f

/-- Numerical algebraic independence of the specialized tuple over ℚ. -/
def NumericalEndpoint : Prop :=
  AlgebraicIndependent ℚ x

/-- The FDSN coefficient field introduces no transcendental constants
over ℚ. This is a useful structural hypothesis for the relative
base-change theorem, but is not by itself silently treated as that
theorem. -/
def CoefficientBaseAlgebraic : Prop :=
  ∀ b : B, IsAlgebraic ℚ b

/-- Exact base-change statement required to compare FDSN's relative
coefficient field with rational algebraic independence. This is kept
as a separate provider so no unproved field-extension lemma is hidden. -/
def RelativeBaseChange : Prop :=
  FDSNEndpoint K B f ↔ RationalGermEndpoint K B f

/-- The selected germ family and numerical family have exactly the
same rational polynomial relation ideal. -/
def PolynomialRelationReflection : Prop :=
  ∀ P : MvPolynomial ι ℚ,
    (aeval f P = 0) ↔ (aeval x P = 0)

/-- Faithful specialization condition: base compatibility and
relation reflection. CoefficientBaseAlgebraic is retained as a
structural subcondition, while RelativeBaseChange records the exact
algebraic-independence transfer that must be proved. -/
def FDSN_OZDI_FAITHFUL_SPECIALIZATION : Prop :=
  CoefficientBaseAlgebraic K B ∧
  RelativeBaseChange K B f ∧
  PolynomialRelationReflection K f x

/-- Relation reflection transfers rational algebraic independence
between the selected germ family and its numerical specialization. -/
theorem rationalGerm_iff_numerical :
    RationalGermEndpoint K B f ↔ NumericalEndpoint ι x := by
  rw [RationalGermEndpoint, NumericalEndpoint, algebraicIndependent_iff]
  constructor
  · intro h P hP
    exact h P ((PolynomialRelationReflection K f x P).mp hP)
  · intro h P hP
    exact h P ((PolynomialRelationReflection K f x P).mpr hP)

/-- The requested conditional equivalence is now a derived theorem
from the two explicit transfer components, rather than an opaque
equivalence obligation. -/
theorem fdsnEndpoint_iff_numerical
    (hBase : RelativeBaseChange K B f)
    (hReflect : PolynomialRelationReflection K f x) :
    FDSNEndpoint K B f ↔ NumericalEndpoint ι x := by
  exact hBase.trans (rationalGerm_iff_numerical K B f x hReflect)

/-- The exact biconditional sought from the CX condition. -/
def ConditionalEquivalenceTarget : Prop :=
  FDSNEndpoint K B f ↔ NumericalEndpoint ι x

/-- The conditional equivalence follows from the faithful-specialization
condition. -/
theorem conditionalEquivalence_of_CX
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x) :
    ConditionalEquivalenceTarget K B f x := by
  exact fdsnEndpoint_iff_numerical K B f x hCX.2.1 hCX.2.2

end FDSNOZDIFaithfulSpecialization
