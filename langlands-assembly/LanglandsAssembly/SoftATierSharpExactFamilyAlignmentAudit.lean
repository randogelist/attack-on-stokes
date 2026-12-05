import LanglandsAssembly.SoftATierSharpExactFamilyAlignment

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open AHVRPNTSharpCutoff
open ExactATierableEndpointReuseAssembly
open SoftATierExactPLSIMasterClosure
open SoftATierSharpExactFamilyAlignment

/-!
# Sharp-cutoff / exact-endpoint family alignment audit

The alignment layer must remain target-free:

* the one-way alignment stores only an exact-family-to-sharp-family
  zero-preserving embedding;
* the reverse alignment stores only the opposite zero-preserving embedding;
* Grand-RH propositions are derived by transport;
* the sharp-cutoff master enters the exact PLSI master only after an explicit
  alignment argument;
* the project-facing theorem may use the standing AHVRPNT hypothesis, but it
  must not add a new Grand-RH or exact-master target axiom.
-/

/-- Zero transport is generic and target-free. -/
example
    {source target : LanglandsFamily}
    (E : LanglandsZeroEmbedding source target)
    (hTarget : GRAND_RH_PLUS target) :
    GRAND_RH_PLUS source :=
  grandRHPlus_of_zeroEmbedding E hTarget

/-- One-way sharp-to-exact alignment is sufficient to move Grand-RH into the
exact endpoint-reuse family. -/
example
    (A : SharpToExactAlignment)
    (hSharp : GRAND_RH_PLUS sharpLanglandsFamily) :
    GRAND_RH_PLUS exactLanglandsFamily :=
  exactGrandRHPlus_of_sharpGrandRHPlus A hSharp

/-- The opposite direction is independent. -/
example
    (A : ExactToSharpAlignment)
    (hExact : GRAND_RH_PLUS exactLanglandsFamily) :
    GRAND_RH_PLUS sharpLanglandsFamily :=
  sharpGrandRHPlus_of_exactGrandRHPlus A hExact

/-- Two-sided family alignment gives exact equivalence without storing RH. -/
example
    (A : SharpExactBiAlignment) :
    GRAND_RH_PLUS sharpLanglandsFamily ↔
      GRAND_RH_PLUS exactLanglandsFamily :=
  sharpGrandRHPlus_iff_exactGrandRHPlus A

/-- The literal AHVRPNT sharp-cutoff master feeds the exact family through the
one-way alignment only. -/
example
    (C : SharpCutoffMasterConditions)
    (A : SharpToExactAlignment)
    (h : AHVRPNT_UNCONDITIONAL) :
    GRAND_RH_PLUS exactLanglandsFamily :=
  exactGrandRHPlus_of_sharpCutoffMaster C A h

/-- Any exact master provider can be reconstructed from the transported
Grand-RH theorem. -/
example
    (C : SharpCutoffMasterConditions)
    (M : ExactMasterBridgePackage)
    (A : SharpToExactAlignment)
    (h : AHVRPNT_UNCONDITIONAL) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  exactMasterPropertiesOfSharpCutoff C M A h

/-- Project-facing form: the standing AHVRPNT hypothesis is visible in the
axiom audit, while the family alignment remains an explicit theorem argument. -/
example
    (C : SharpCutoffMasterConditions)
    (A : SharpToExactAlignment) :
    SoftATierExactPLSIMasterClosure.FormalProperties
      SoftATierExactPLSIMasterClosure.exactMasterBridgePackage :=
  REGISTERED_SHARP_CUTOFF_TO_EXACT_MASTER C A

/-- The equivalence atlas itself requires only the two-sided family alignment. -/
example
    (A : SharpExactBiAlignment) :
    SharpExactGrandRHEquivalenceAtlas A :=
  sharpExactGrandRHEquivalenceAtlas A

#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.grandRHPlus_of_zeroEmbedding
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.exactGrandRHPlus_of_sharpGrandRHPlus
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.sharpGrandRHPlus_of_exactGrandRHPlus
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.sharpGrandRHPlus_iff_exactGrandRHPlus
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.exactGrandRHPlus_of_sharpCutoffMaster
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.exactMasterPropertiesOfSharpCutoff
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.REGISTERED_SHARP_CUTOFF_TO_EXACT_MASTER
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.sharpExactGrandRHEquivalenceAtlas
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional
#print axioms LanglandsAssembly.SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

end LanglandsAssembly
