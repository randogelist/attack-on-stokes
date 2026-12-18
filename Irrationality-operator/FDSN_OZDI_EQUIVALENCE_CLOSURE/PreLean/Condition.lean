import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.MvPolynomial.Eval
import OZDI.Spine.Receiver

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
variable (B : Type*) [Field B] [Algebra ℚ B] [Algebra B K]
  [IsScalarTower ℚ B K]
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

/-- Exact index identification of the numerical family with the
canonical OZDI jet tuple. -/
def NumericalFamilyIdentification : Prop :=
  ∃ e : ι ≃ (ℕ × ℕ), ∀ i, x i = OZDI.jet (e i)

/-- The selected germ family and numerical family have exactly the
same rational polynomial relation ideal. -/
def PolynomialRelationReflection : Prop :=
  ∀ P : MvPolynomial ι ℚ,
    (aeval f P = 0) ↔ (aeval x P = 0)

/-- Faithful specialization condition: exact coefficient-base
transfer, polynomial relation reflection, and numerical family
identification. The weaker-looking claim that B is algebraic over ℚ
is deliberately NOT required: the actual FDSN coefficientField
contains the argument germ, which is transcendental. -/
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
    exact h P ((PolynomialRelationReflection K f x P).mp hP)
  · intro h P hP
    exact h P ((PolynomialRelationReflection K f x P).mpr hP)

/-- The requested conditional equivalence is now a derived theorem
from the two explicit transfer components, rather than an opaque
equivalence obligation. -/
theorem fdsnEndpoint_iff_numerical
    (hBase : RelativeBaseChange K B f)
    (hReflect : PolynomialRelationReflection K f x) :
    FDSNEndpoint K B f ↔ NumericalEndpoint x := by
  exact hBase.trans (rationalGerm_iff_numerical K B f x hReflect)

/-- The exact biconditional sought from the CX condition. -/
def ConditionalEquivalenceTarget : Prop :=
  FDSNEndpoint K B f ↔ NumericalEndpoint x

/-- The conditional equivalence follows from the faithful-specialization
condition. -/
theorem conditionalEquivalence_of_CX
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x) :
    ConditionalEquivalenceTarget K B f x := by
  exact fdsnEndpoint_iff_numerical K B f x hCX.1 hCX.2.1


/-- The explicit numerical family identification transports
algebraic independence between the selected index type and the
canonical OZDI jet index. -/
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

/-- The full specialization condition yields the exact FDSN-to-OZDI
biconditional after the coefficient-base and relation-reflection
transfers have been discharged. -/
theorem fdsnEndpoint_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x) :
    FDSNEndpoint K B f ↔ OZDI.Statement :=
  (conditionalEquivalence_of_CX K B f x hCX).trans
    (numericalEndpoint_iff_OZDI ι x hCX.2.2)

end FDSNOZDIFaithfulSpecialization
