import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import OZDI.Spine.Receiver

/-!
# FDSN_OZDI_EQUIVALENCE_CLOSURE — faithful point-specialization contract

FDSP2 proves algebraic independence of analytic germs at infinity.
OZDI asks for algebraic independence of their selected values at
one finite point. The map from germs to that point is not automatic.

The condition below isolates the exact missing implication:
a rational polynomial relation at the point must lift to a relation
of the analytic germs. The reverse implication follows from
analytic continuation / identity transfer.

No whole-germ-field embedding into ℂ is asserted.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

universe u

variable {ι : Type u}
variable (K : Type*) [CommRing K] [Algebra ℚ K]
variable (f : ι → K)
variable (x : ι → ℂ)

/-- FDSN's rational germ-level endpoint for the selected family. -/
def FDSNGermEndpoint : Prop :=
  AlgebraicIndependent ℚ f

/-- Numerical algebraic independence of the specialized values. -/
def NumericalEndpoint : Prop :=
  AlgebraicIndependent ℚ x

/-- Analytic identity transfer: a polynomial relation of germs
continues to the selected finite evaluation point. -/
def AnalyticRelationDescent : Prop :=
  ∀ P : MvPolynomial ι ℚ, aeval f P = 0 → aeval x P = 0

/-- No exceptional algebraic specialization: a polynomial relation
at the finite point already holds as a relation of the germs. -/
def NoExceptionalSpecialization : Prop :=
  ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval f P = 0

/-- Faithful specialization means equality of the rational
polynomial-relation ideals at the germ and numerical levels. -/
def PolynomialRelationReflection : Prop :=
  AnalyticRelationDescent K f x ∧ NoExceptionalSpecialization K f x

/-- Explicit index identification with the canonical OZDI jet tuple. -/
def NumericalFamilyIdentification : Prop :=
  ∃ e : ι ≃ (ℕ × ℕ), ∀ i, x i = OZDI.jet (e i)

/-- The exact CX input needed to turn FDSP2 germ independence into
numerical OZDI independence, and conversely. -/
def FDSN_OZDI_FAITHFUL_SPECIALIZATION : Prop :=
  PolynomialRelationReflection K f x ∧ NumericalFamilyIdentification x

/-- Under faithful point-specialization, rational germ independence
is equivalent to numerical algebraic independence. -/
theorem germ_iff_numerical
    (hReflect : PolynomialRelationReflection K f x) :
    FDSNGermEndpoint K f ↔ NumericalEndpoint x := by
  rw [FDSNGermEndpoint, NumericalEndpoint, algebraicIndependent_iff]
  constructor
  · intro h P hP
    exact h P (hReflect.1 P hP)
  · intro h P hP
    exact h P (hReflect.2 P hP)

/-- The canonical numerical family identification transports
algebraic independence to OZDI.Statement. -/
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

/-- Conditional equivalence for the selected FDSN germ family. -/
theorem fdsnGerm_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    FDSNGermEndpoint K f ↔ OZDI.Statement :=
  (germ_iff_numerical K f x hCX.1).trans
    (numericalEndpoint_iff_OZDI ι x hCX.2)

/-- The already native-work-passed numerical receiver equivalence. -/
theorem numericalOZDI_iff_PFA :
    OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation :=
  FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation

/-- Full conditional chain: rational FDSN germ independence iff
P-functional annihilation iff numerical OZDI. -/
theorem conditional_FDSN_PFA_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    (FDSNGermEndpoint K f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) := by
  constructor
  · exact (fdsnGerm_iff_OZDI K f x hCX).trans numericalOZDI_iff_PFA
  · exact numericalOZDI_iff_PFA.symm

end FDSNOZDIFaithfulSpecialization
