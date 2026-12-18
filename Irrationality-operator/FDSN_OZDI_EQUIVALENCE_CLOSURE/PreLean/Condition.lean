import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import OZDI.Spine.Receiver

/-!
# FDSN_OZDI_EQUIVALENCE_CLOSURE — faithful specialization contract

FDSP2 proves faithful realization from convergent arithmetic
functions to right-half-plane analytic germs. It does NOT
automatically prove faithful evaluation of those germs at a finite
point.

We distinguish:
- the actual FDSN relative endpoint over its coefficient field;
- its rational germ shadow, obtained by restrictScalars;
- the numerical OZDI endpoint.

The natural conditional equivalence is for the rational germ shadow.
A biconditional for the stronger relative endpoint additionally
requires RelativeBaseChange, which is not supplied by FDSP2.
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

/-- Optional stronger base-change assertion. It would make the
full relative FDSN endpoint equivalent to its rational shadow, but
it is not needed for the natural rational-shadow equivalence. -/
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

/-- The numerical faithful-specialization CX. FDSP2's germ
faithfulness is supplied separately by FDSP2FaithfulGerm.lean. -/
def FDSN_OZDI_FAITHFUL_SPECIALIZATION : Prop :=
  PolynomialRelationReflection K f x ∧ NumericalFamilyIdentification x

/-- Stronger condition required only if the user wants the
full relative FDSN endpoint itself, rather than its rational germ
shadow, to be equivalent to PFA/OZDI. -/
def FullRelativeEquivalenceCondition : Prop :=
  RelativeBaseChange K B f ∧
  FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x

/-- Relation reflection transfers rational algebraic independence
between the selected germ family and its numerical specialization. -/
theorem rationalGerm_iff_numerical
    (hReflect : PolynomialRelationReflection K f x) :
    RationalGermEndpoint K B f ↔ NumericalEndpoint x := by
  rcases hReflect with ⟨hDown, hUp⟩
  rw [RationalGermEndpoint, NumericalEndpoint, algebraicIndependent_iff]
  constructor
  · intro h P hP
    exact h P (hUp P hP)
  · intro h P hP
    exact h P (hDown P hP)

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

/-- The rational FDSN germ shadow is conditionally equivalent to
numerical OZDI. -/
theorem rationalGerm_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    RationalGermEndpoint K B f ↔ OZDI.Statement :=
  (rationalGerm_iff_numerical K B f x hCX.1).trans
    (numericalEndpoint_iff_OZDI ι x hCX.2)

/-- The stronger relative FDSN endpoint is equivalent to OZDI only
if the additional RelativeBaseChange condition is supplied. -/
theorem fdsnEndpoint_iff_OZDI
    (hBase : RelativeBaseChange K B f)
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    FDSNEndpoint K B f ↔ OZDI.Statement :=
  hBase.trans (rationalGerm_iff_OZDI K B f x hCX)


/-- Combined CX condition for a literal biconditional using the
full relative FDSN endpoint over coefficientField. It contains:
(1) relative-to-rational base-change, and
(2) faithful specialization of the rational germ relation ideal
to the numerical OZDI tuple. -/
def FullFDSN_OZDI_EQUIVALENCE_CONDITION : Prop :=
  RelativeBaseChange K B f ∧
  FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x

end FDSNOZDIFaithfulSpecialization
