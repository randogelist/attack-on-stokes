import LanglandsAssembly.SoftATierCharacterwiseAHVRPNTPrimeWindowClosure
import LanglandsAssembly.SoftATierSharpExactFamilyAlignment

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierCharacterwiseSharpExactMaster

open AHVRPNTATierToSharp
open AHVRPNTSharpCutoff
open SoftATierAHVRPNTPrimeWindowSatakeGramReduction
open SoftATierCharacterwiseAHVRPNTPrimeWindowClosure
open SoftATierSharpExactFamilyAlignment
open SoftATierExactPLSIMasterClosure

/-!
# Characterwise AHVRPNT to exact PLSI master

This module removes the separately admitted sharp-cutoff reconstruction axiom
from the sharp-to-exact integration route.

A characterwise family of registered `PrincipalAHVRPNT` endpoints is first
identified with the literal sharp prime/zero statistics.  The existing adapter
then proves `AHVRPNT_UNCONDITIONAL` as a theorem.  The literal sharp-cutoff
master produces Grand-RH on its abstract family.  Finally an explicit
zero-preserving family alignment transports that result to the exact
endpoint-reuse family, where the exact PLSI master is reconstructed.

The same exact master can alternatively be reached from finite-place Ramanujan
through the prime-window positive Satake Gram reduction.

No selected inhabitant of the characterwise endpoint, family alignment, or
prime-window reduction is asserted here.  No RH-level proposition is a field of
any of these input structures.
-/

/-- Characterwise AHVRPNT reconstruction, transported through the sharp master
and the family alignment, reconstructs any exact PLSI master provider. -/
def exactMasterOfCharacterwiseAHVRPNT
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    (M : ExactMasterBridgePackage)
    (A : SharpToExactAlignment) :
    SoftATierExactPLSIMasterClosure.FormalProperties M := by
  have hSharp : AHVRPNT_UNCONDITIONAL :=
    AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT E
  exact exactMasterPropertiesOfSharpCutoff C M A hSharp

/-- Project-selected exact master, still generic in the characterwise endpoint
and the family alignment. -/
theorem CHARACTERWISE_AHVRPNT_TO_EXACT_MASTER
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    (A : SharpToExactAlignment) :
    SoftATierExactPLSIMasterClosure.FormalProperties
      SoftATierExactPLSIMasterClosure.exactMasterBridgePackage :=
  exactMasterOfCharacterwiseAHVRPNT
    E C SoftATierExactPLSIMasterClosure.exactMasterBridgePackage A

/-- Ramanujan reaches exact-family Grand-RH through the sharp prime-window
replacement atlas and the same family alignment. -/
theorem exactGrandRHPlusOfRamanujan
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (A : SharpToExactAlignment)
    (hRamanujan : RAMANUJAN_GL C.satake) :
    GRAND_RH_PLUS SoftATierSharpExactFamilyAlignment.exactLanglandsFamily := by
  have hSharp : GRAND_RH_PLUS sharpLanglandsFamily :=
    (sharpCutoffPrimeWindowReplacementAtlas C P).grandIffRamanujan.mpr hRamanujan
  exact exactGrandRHPlus_of_sharpGrandRHPlus A hSharp

/-- Ramanujan reconstructs any exact PLSI master through the prime-window
positive reduction and family alignment. -/
def exactMasterOfRamanujan
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (M : ExactMasterBridgePackage)
    (A : SharpToExactAlignment)
    (hRamanujan : RAMANUJAN_GL C.satake) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  SoftATierExactPLSIMasterClosure.formalPropertiesOfGrandRHPlus M
    (exactGrandRHPlusOfRamanujan C P A hRamanujan)

/-- Combined investigation package.  It contains proof-producing maps, not an
inhabitant of either characterwise AHVRPNT or Ramanujan. -/
structure ExactMasterDualRoute
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (A : SharpToExactAlignment) where
  fromCharacterwiseAHVRPNT :
    CharacterwiseSharpAHVRPNTEndpoint →
      SoftATierExactPLSIMasterClosure.FormalProperties
        SoftATierExactPLSIMasterClosure.exactMasterBridgePackage
  fromRamanujan :
    RAMANUJAN_GL C.satake →
      SoftATierExactPLSIMasterClosure.FormalProperties
        SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

/-- Construct the two-route exact-master investigation surface. -/
def exactMasterDualRoute
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (A : SharpToExactAlignment) :
    ExactMasterDualRoute C P A where
  fromCharacterwiseAHVRPNT := fun E =>
    CHARACTERWISE_AHVRPNT_TO_EXACT_MASTER E C A
  fromRamanujan := fun h =>
    exactMasterOfRamanujan
      C P SoftATierExactPLSIMasterClosure.exactMasterBridgePackage A h

/-- The two routes share the same exact-master target. -/
theorem SOFT_A_TIER_CHARACTERWISE_SHARP_EXACT_MASTER_DUAL_ROUTE
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (A : SharpToExactAlignment) :
    Nonempty (ExactMasterDualRoute C P A) :=
  ⟨exactMasterDualRoute C P A⟩

end SoftATierCharacterwiseSharpExactMaster
end LanglandsAssembly
