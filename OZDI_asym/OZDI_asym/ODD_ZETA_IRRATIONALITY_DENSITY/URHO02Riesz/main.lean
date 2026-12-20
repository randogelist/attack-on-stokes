import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Descent

/-!
Direct check of the URH receiver at the Dedekind slot.
The independent prime estimate is under Spine.Estimates. Its proof
obligations and native evidence are separate from this check.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open SplitPNT Infrastructure TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

/-- Replace O02 at its sole use. The other five frozen premises
are unchanged. The separate arithmetic O02 implication stays open. -/
theorem URH_of_galois_grh_direct {T : Tower} (data : TowerBackground T)
    (grh : GALOIS_DEDEKIND_RH)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  universal_of_galois_grh selectedFamilies data grh g h f m

#print axioms cofinalLaw_of_grh
#print axioms cofinalLaw_of_O02
#print axioms stripLaw_of_cofinal
#print axioms grh_iff_continuations_and_cofinal
#print axioms literal_of_cofinal
#print axioms literal_of_galois_grh
#print axioms universal_of_galois_grh
#print axioms URH_of_galois_grh_direct

end Secondgen.Admission.OddURH.O02Riesz

end
