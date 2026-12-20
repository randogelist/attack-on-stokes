import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProjectAttachment.Spine.Providers
import FiniteHeckeGRH.Axioms
import ArtinRH.Axioms

/-!
# Selected URH and the full downward RH family

The explicit-data version is ProjectAttachment.tree_native.
Here the two project assumptions are used at their original types.
The family data are fixed by RHAX00. Completions, lifts, all-field
rows, Grand tests and motivic input remain explicit hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ProjectAttachment

open TheEndOfRH TheEndOfRH.RHAxioms SelectedRealization

variable {A : Completions}

theorem project_axioms (r : Lifts A) (h : AllIdealRows r)
    (test : ∀ g, GrandTest (A g)) (orders : ∀ m, WX05.OrderCase m) :
    RHOnlyResults selectedUniversal selectedFamilies :=
  tree r h RHAX04_CLASS_FIELD_PRODUCT RHAX05_BRAUER_ORDERS test orders

theorem project_detection (r : Lifts A) (h : AllIdealRows r)
    (test : ∀ g, GrandTest (A g)) (detect : MotivicDetection) :
    RHOnlyResults selectedUniversal selectedFamilies :=
  tree_detect r h RHAX04_CLASS_FIELD_PRODUCT RHAX05_BRAUER_ORDERS test detect

/-- Fieldwise conclusion with no finite-Hecke, Artin or motivic input. -/
theorem project_dedekind (r : Lifts A) (h : AllIdealRows r)
    (test : ∀ g, GrandTest (A g)) : ALL_FIELD_DEDEKIND_RH := by
  intro K f nf
  obtain ⟨L, hl⟩ := h K
  exact field_of_lift (r L) hl (test (r L).g)

#print axioms continuation_of_exact
#print axioms all_iff
#print axioms character_line
#print axioms brauerOfGerms
#print axioms WX03.Cyclotomic.supply
#print axioms tree_native
#print axioms tree_blocks
#print axioms tree_image
#print axioms project_dedekind
#print axioms project_axioms
#print axioms project_detection

end Secondgen.Admission.OddURH.ProjectAttachment

end
