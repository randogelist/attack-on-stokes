import LanglandsAssembly.SoftATierCharacterwiseSharpExactMaster

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open AHVRPNTATierToSharp
open AHVRPNTSharpCutoff
open SoftATierAHVRPNTPrimeWindowSatakeGramReduction
open SoftATierCharacterwiseSharpExactMaster
open SoftATierSharpExactFamilyAlignment
open SoftATierExactPLSIMasterClosure

/-!
# Characterwise sharp-to-exact master audit

The characterwise route must derive the literal sharp reconstruction theorem
from its endpoint package, rather than consume the separately admitted
`ahvrpntUnconditional` axiom.  The family alignment remains an explicit
argument.  The Ramanujan route remains an alternative explicit theorem
argument through the prime-window positive Gram reduction.

No selected endpoint, alignment, reduction, Ramanujan inhabitant, or new
RH-level proposition is introduced here.
-/

/-- Arbitrary characterwise endpoint reconstructs an arbitrary exact master. -/
example
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    (M : ExactMasterBridgePackage)
    (A : SharpToExactAlignment) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  exactMasterOfCharacterwiseAHVRPNT E C M A

/-- Project-selected master is a theorem consequence of the same visible inputs. -/
example
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    (A : SharpToExactAlignment) :
    SoftATierExactPLSIMasterClosure.FormalProperties
      SoftATierExactPLSIMasterClosure.exactMasterBridgePackage :=
  CHARACTERWISE_AHVRPNT_TO_EXACT_MASTER E C A

/-- Ramanujan remains a separate input route. -/
example
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (A : SharpToExactAlignment)
    (h : RAMANUJAN_GL C.satake) :
    GRAND_RH_PLUS SoftATierSharpExactFamilyAlignment.exactLanglandsFamily :=
  exactGrandRHPlusOfRamanujan C P A h

/-- The same Ramanujan route reconstructs the exact proof-carrying master. -/
example
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (M : ExactMasterBridgePackage)
    (A : SharpToExactAlignment)
    (h : RAMANUJAN_GL C.satake) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  exactMasterOfRamanujan C P M A h

/-- The dual-route surface stores only proof-producing functions. -/
example
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (A : SharpToExactAlignment) :
    Nonempty (ExactMasterDualRoute C P A) :=
  SOFT_A_TIER_CHARACTERWISE_SHARP_EXACT_MASTER_DUAL_ROUTE C P A

#print axioms LanglandsAssembly.AHVRPNTATierToSharp.AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT
#print axioms LanglandsAssembly.SoftATierCharacterwiseSharpExactMaster.exactMasterOfCharacterwiseAHVRPNT
#print axioms LanglandsAssembly.SoftATierCharacterwiseSharpExactMaster.CHARACTERWISE_AHVRPNT_TO_EXACT_MASTER
#print axioms LanglandsAssembly.SoftATierCharacterwiseSharpExactMaster.exactGrandRHPlusOfRamanujan
#print axioms LanglandsAssembly.SoftATierCharacterwiseSharpExactMaster.exactMasterOfRamanujan
#print axioms LanglandsAssembly.SoftATierCharacterwiseSharpExactMaster.exactMasterDualRoute
#print axioms LanglandsAssembly.SoftATierCharacterwiseSharpExactMaster.SOFT_A_TIER_CHARACTERWISE_SHARP_EXACT_MASTER_DUAL_ROUTE
#print axioms LanglandsAssembly.SoftATierSharpExactFamilyAlignment.grandRHPlus_of_zeroEmbedding
#print axioms LanglandsAssembly.SoftATierExactPLSIMasterClosure.exactMasterBridgePackage
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional

end LanglandsAssembly
