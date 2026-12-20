import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Literal

/-!
# URH from a single split-prime input for the field component

The direct theorem uses only the eventual tower background and
the four upper project inputs. The earlier stronger background and
the all-field endpoints remain available.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open Infrastructure LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

/-- Direct route to the same selected URH predicate. This statement has
no premise asserting the existence of all Dedekind continuations. -/
theorem URH_of_tower_potential {T : Tower} (data : TowerBackground T)
    (cx : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  universal_of_literal selectedFamilies (literal_of_fourth data cx) g h f m

/-- The sharp estimate passes through the very same potential endpoint. -/
theorem URH_of_tower_split {T : Tower} (data : TowerBackground T)
    (cx : CX_PNT_SPLIT T)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (fourth_of_split cx) g h f m

/-- §136.1 with the sharp splitting PNT of §131.1. -/
theorem selected_of_split (data : FieldBackground) {T : Tower} (cx : CX_PNT_SPLIT T)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  Infrastructure.of_fields selectedFamilies (all_fields_of_split data cx) g h f m

/-- §136.1 with the fourth-power first Riesz mean of §135.1. -/
theorem selected_of_fourth (data : FieldBackground) {T : Tower}
    (cx : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  Infrastructure.of_fields selectedFamilies (all_fields_of_fourth data cx) g h f m

/-- A single arithmetic premise supplies both the cofinal tower and the
fourth-power estimates. The remaining arguments are stated individually. -/
theorem URH_of_split_potential (data : FieldBackground)
    (cx : ∃ T : Tower, CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal := by
  obtain ⟨T, estimate⟩ := cx
  exact selected_of_fourth data estimate g h f m

#print axioms prefix_eq_riesz
#print axioms fieldWeight_le_logMul
#print axioms theta_bound
#print axioms riesz_bound
#print axioms interpolate
#print axioms sharp_riesz
#print axioms sharp_fourth
#print axioms fourth_of_split
#print axioms sharp_mean
#print axioms fourth_mean
#print axioms minus_bound
#print axioms shifted_nonzero
#print axioms polar_nonzero
#print axioms level_nonzero
#print axioms Tower.covers
#print axioms select_level_after
#print axioms select_level
#print axioms transfer_of_factor
#print axioms transfer_zero
#print axioms strip_window
#print axioms represented_line
#print axioms literal_of_means
#print axioms literal_of_fourth
#print axioms fields_with_existence
#print axioms sector_of_literal
#print axioms universal_of_literal
#print axioms all_fields_of_means
#print axioms all_fields_of_split
#print axioms all_fields_of_fourth
#print axioms selected_of_split
#print axioms selected_of_fourth
#print axioms URH_of_split_potential
#print axioms URH_of_tower_split
#print axioms URH_of_tower_potential

end Secondgen.Admission.OddURH.SplitPNT

end
