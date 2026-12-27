import CanonicalURH.Spine.Comparison
import CanonicalURH.Spine.Covariance
import CanonicalURH.Spine.Local

/-! URH v1. Keep the two family interfaces distinct. Completion remembers
the descriptor and its actual meromorphic continuation. -/
set_option autoImplicit false
noncomputable section
namespace URH
open TheEndOfRH TheEndOfRH.RHAxioms

abbrev Family := LanglandsAssembly.UniversalCompletedLFamily
abbrev Registry (D : Type*) := CanonicalURH.Registry D

variable {D : Type*} (R : Registry D)

abbrev Descriptor (_R : Registry D) := D
abbrev Completion := R.Completed
abbrev Mark : Completion R → ℂ → Prop := R.marks
abbrev Line := CanonicalURH.Line

/-- B12 tests an OZDI family. Its entire row must come from one completion. -/
def Admissible : OZDI.ZeroFamily → Prop := CanonicalURH.admission (Mark R)
abbrev Full := BKQRHDualHB.FullURH
abbrev Identification (U : Family) :=
  URHCXSpine.Reciprocal.Identification (Completion R) (Mark R) U
abbrev ZeroCover := TheEndOfRH.ZeroCover

def Total : Prop := ∀ d : Descriptor R, ∃ f, R.Comp d f
def Arithmetic : Prop := Full (Admissible R)
def Canonical : Prop := Total R ∧ Arithmetic R
def Selected : Prop := UNIVERSAL_RH selectedUniversal

theorem admission_iff :
    Full (Admissible R) ↔ ∀ j : Completion R, ∀ z, Mark R j z → z.re = 1/2 :=
  CanonicalURH.full_singletons R.marks

theorem identification_iff {U : Family} (e : Identification R U) :
    Arithmetic R ↔ UNIVERSAL_RH U :=
  CanonicalURH.full_identified R.marks e

theorem total_iff : Total R ↔ Function.Surjective R.descriptor :=
  R.total_iff

theorem sector_reduction (s : R.Inputs) :
    Arithmetic R ↔ Line (R.zeros .cusp) ∧ Line (R.zeros .motive \ R.zeros .cusp) :=
  R.arithmetic_split s

theorem classical_reduction (p : R.ClassicalData) :
    R.zeros .zeta = R.zeros .finiteHecke ∧
    R.zeros .finiteHecke = R.zeros .artin ∧
    (R.zeros .zeta ∪ R.zeros .finiteHecke ∪ R.zeros .artin ∪
      R.zeros .cusp ∪ R.zeros .isobaric) = R.zeros .cusp :=
  CanonicalURH.sector_reduction (R.classical_inputs p)

/-- The existence and coverage of the motivic sector both follow from
the two half-plane product identities and their compatibility data. -/
theorem motivic_reduction (hr : CanonicalURH.regularRows (R.rows .cusp))
    (p : R.LocalProducts) :
    R.MotiveTotal ∧ R.zeros .motive ⊆ R.zeros .cusp :=
  ⟨R.motive_total p, R.local_cover hr p⟩

theorem selected_residual_iff (s : R.Inputs) (c : R.ClassicalTotal)
    (hu : Selected) :
    Canonical R ↔ R.MotiveTotal ∧
      Line (R.zeros .cusp \ CanonicalURH.unionMarks selectedUniversal) ∧
      Line (R.zeros .motive \ (CanonicalURH.unionMarks selectedUniversal ∪ R.zeros .cusp)) :=
  R.beyond_selected s c hu

theorem canonical_iff (s : R.Inputs) (c : R.ClassicalTotal)
    (h : CanonicalURH.Twists (R.zeros .cusp)) :
    Canonical R ↔ R.MotiveTotal ∧ R.zeros .cusp = CanonicalURH.H ∧
      CanonicalURH.reSet (R.zeros .motive) ⊆ CanonicalURH.reSet (R.zeros .cusp) := by
  refine (R.complete_split s c).trans ?_
  exact and_congr Iff.rfl (and_congr (CanonicalURH.line_iff_critical h)
    (CanonicalURH.motive_cover h _))

end URH
end
