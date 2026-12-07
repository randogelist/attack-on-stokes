import MasterPackage

set_option autoImplicit false
noncomputable section

namespace MasterPackage

/-!
# Conditional formal closure

This module isolates the first canonical soft closure of `MASTER_PACKAGE`.

The theorem has one explicit accepted background `AXInputs` and exactly two
work obligations:

* `WX_MASTER_AHVR`: the concrete AHVR correlation-completion formulation;
* `WX_MASTER_EQUIVALENCE_ATLAS`: equivalence of the AHVR face with the
  GP/HVR/BKQR/Herglotz faces.

No Challenger is an input.  All Challenger exits are inherited from the
theoremic specialisation layer in `MasterPackage`.
-/

/-- Five formulations over an arbitrary explicit AX background. -/
def FORMULATIONS_OF_AX
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : AXInputs)
    (gp hvr bkqr herglotz : Prop) : Formulations where
  ahvr := AHVRMasterFormulation U AX
  gp := gp
  hvr := hvr
  bkqr := bkqr
  herglotz := herglotz

/--
Explicit soft-closure input packet.  The AX background is a theorem argument,
not hidden inside this structure.
-/
structure ConditionalFormalClosureInputs
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : AXInputs)
    (gp hvr bkqr herglotz : Prop) : Prop where
  WX_MASTER_AHVR :
    AHVRMasterFormulation U AX
  WX_MASTER_EQUIVALENCE_ATLAS :
    MasterEquivalenceAtlas
      (FORMULATIONS_OF_AX U AX gp hvr bkqr herglotz)

/--
Fully decomposed conditional formal closure.

The only non-AX obligations are the two `WX_*` binders displayed in the
signature.  No target Challenger occurs among the assumptions.
-/
theorem MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : AXInputs)
    (gp hvr bkqr herglotz : Prop)
    (WX_MASTER_AHVR : AHVRMasterFormulation U AX)
    (WX_MASTER_EQUIVALENCE_ATLAS :
      MasterEquivalenceAtlas
        (FORMULATIONS_OF_AX U AX gp hvr bkqr herglotz)) :
    MASTER_PACKAGE (FORMULATIONS_OF_AX U AX gp hvr bkqr herglotz) ∧
      CHALLENGERS U := by
  have hmaster :
      MASTER_PACKAGE (FORMULATIONS_OF_AX U AX gp hvr bkqr herglotz) :=
    MASTER_PACKAGE_OF_AHVR
      (FORMULATIONS_OF_AX U AX gp hvr bkqr herglotz)
      WX_MASTER_EQUIVALENCE_ATLAS
      WX_MASTER_AHVR
  have hchallengers : CHALLENGERS U :=
    AHVR_MASTER_FORMULATION_DEFEATS_CHALLENGERS
      U AX WX_MASTER_AHVR
  exact ⟨hmaster, hchallengers⟩

/-- Bundled form of the same conditional closure. -/
theorem MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : AXInputs)
    (gp hvr bkqr herglotz : Prop)
    (inputs : ConditionalFormalClosureInputs U AX gp hvr bkqr herglotz) :
    MASTER_PACKAGE (FORMULATIONS_OF_AX U AX gp hvr bkqr herglotz) ∧
      CHALLENGERS U :=
  MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
    U AX gp hvr bkqr herglotz
    inputs.WX_MASTER_AHVR
    inputs.WX_MASTER_EQUIVALENCE_ATLAS

/-- Registered-project specialization of the explicit input packet. -/
abbrev RegisteredConditionalFormalClosureInputs
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (gp hvr bkqr herglotz : Prop) : Prop :=
  ConditionalFormalClosureInputs
    U REGISTERED_AX_INPUTS gp hvr bkqr herglotz

/--
Canonical registered conditional closure.

The AX side is exactly `REGISTERED_AX_INPUTS`, copied from the existing
A-Tierable endpoint registry.  The theorem remains conditional on the same two
visible `WX_*` obligations.
-/
theorem REGISTERED_AX_CONDITIONAL_FORMAL_CLOSURE
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (gp hvr bkqr herglotz : Prop)
    (inputs :
      RegisteredConditionalFormalClosureInputs U gp hvr bkqr herglotz) :
    MASTER_PACKAGE
        (FORMULATIONS_OF_AX
          U REGISTERED_AX_INPUTS gp hvr bkqr herglotz) ∧
      CHALLENGERS U :=
  MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE
    U REGISTERED_AX_INPUTS gp hvr bkqr herglotz inputs

/--
Registered fully-decomposed front door.  This is the preferred audit endpoint
because both work obligations remain visible directly in the theorem type.
-/
theorem REGISTERED_AX_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (gp hvr bkqr herglotz : Prop)
    (WX_MASTER_AHVR :
      AHVRMasterFormulation U REGISTERED_AX_INPUTS)
    (WX_MASTER_EQUIVALENCE_ATLAS :
      MasterEquivalenceAtlas
        (FORMULATIONS_OF_AX
          U REGISTERED_AX_INPUTS gp hvr bkqr herglotz)) :
    MASTER_PACKAGE
        (FORMULATIONS_OF_AX
          U REGISTERED_AX_INPUTS gp hvr bkqr herglotz) ∧
      CHALLENGERS U :=
  MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
    U REGISTERED_AX_INPUTS gp hvr bkqr herglotz
    WX_MASTER_AHVR WX_MASTER_EQUIVALENCE_ATLAS

#print axioms MasterPackage.MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
#print axioms MasterPackage.REGISTERED_AX_CONDITIONAL_FORMAL_CLOSURE
#print axioms MasterPackage.REGISTERED_AX_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED

end MasterPackage
