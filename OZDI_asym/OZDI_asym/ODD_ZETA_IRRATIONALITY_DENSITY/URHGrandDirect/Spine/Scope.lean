import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGrandDirect.Spine.Arithmetic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Scope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXResidual

/-!
Logical tests of sufficiency for the interfaces. These tests never
replace a label of selectedUniversal. The auxiliary functions are not
claimed to be genuine L-functions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandDirect.Sufficiency

open LanglandsAssembly TheEndOfRH
open LanglandsAssembly.GrandRHArithmeticSkeleton

/-- All positive-degree zero tests pass vacuously in this type. -/
def emptyUniverse : AutomorphicUniverse where
  NumberField := Empty
  Cuspidal := fun _ _ => Empty
  standardL := fun k => nomatch k

theorem fields_need_coverage :
    GRAND_RH_on emptyUniverse ∧ ¬ O04.GL1Model trivialHeckeSector emptyUniverse := by
  constructor
  · intro k
    exact Empty.elim k
  · intro model
    obtain ⟨k, _⟩ := model (WX03.Cyclotomic.continuation 1).toLiteralValue
    exact Empty.elim k

variable {U : AutomorphicUniverse} {M : StripLFamily}

/-- The degree-one zero law and literal law cannot supply models for
arbitrary strip families, even after removing character presentations. -/
theorem hecke_needs_data (hd : LiteralLaw) (cx : GRAND_RH_on U) :
    ¬ O04.GL1Model (R03.remainder R03.Scope.bad) U :=
  fun p => R03.Scope.bad_not_rh
    (restore hd R03.Scope.bad (O04.line_of_gl1 p (O04.gl1_of_grand cx)))

theorem finite_needs_data (hd : LiteralLaw) (cx : GRAND_RH_on U) :
    ¬ FiniteMatch (R03.remainder R03.Scope.bad) U :=
  fun p => R03.Scope.bad_not_rh (restore hd R03.Scope.bad (finite_line hd p cx))

theorem motivic_needs_data (hd : LiteralLaw) (cx : GRAND_RH_on U)
    (pm : O04.StandardProducts M U) :
    ¬ O04.Identifies (R03.remainder R03.Scope.bad) M :=
  fun p => R03.Scope.bad_not_rh
    (restore hd R03.Scope.bad (O04.line_of_identification p (O04.line_of_products pm cx)))

theorem grand_needs_data (hd : LiteralLaw) (cx : GRAND_RH_on U) :
    ¬ GrandMatch Scope.leftGrand U := by
  intro p
  have line := grand_of_cover hd (cover_of_match p) cx
  have h := line () _ Scope.left_mark
  norm_num at h

/-- Even a full realization on the other coordinates places no
constraint on the unspecified motivic component of an arbitrary record. -/
theorem independent_motive {F : RHFamilyData} (a : Realization F U)
    (cx : GRAND_RH_on U) (pm : O04.StandardProducts M U) :
    ∃ F' : RHFamilyData, F'.grand = F.grand ∧ F'.hecke = F.hecke ∧
      F'.finiteHecke = F.finiteHecke ∧ F'.dedekind = F.dedekind ∧
      Realization F' U ∧ ¬ O04.Identifies (R03.remainder F'.motivic) M ∧
      ¬ UNIVERSAL_RH (canonicalFamily F') := by
  let F' : RHFamilyData := { F with motivic := R03.Scope.bad }
  have a' : Realization F' U := ⟨a.fields, a.grand, a.hecke, a.finite⟩
  have hd := literal_of_trivial a.fields cx
  refine ⟨F', rfl, rfl, rfl, rfl, a', motivic_needs_data hd cx pm, ?_⟩
  intro hu
  exact R03.Scope.bad_not_rh (restore hd R03.Scope.bad ((canonical_iff_motivic a' cx).mp hu))

#print axioms fields_need_coverage
#print axioms grand_needs_data
#print axioms hecke_needs_data
#print axioms finite_needs_data
#print axioms motivic_needs_data
#print axioms independent_motive

end Secondgen.Admission.OddURH.GrandDirect.Sufficiency

end
