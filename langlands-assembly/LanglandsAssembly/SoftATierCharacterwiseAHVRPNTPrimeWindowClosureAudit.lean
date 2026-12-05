import LanglandsAssembly.SoftATierCharacterwiseAHVRPNTPrimeWindowClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open AHVRPNTATierToSharp
open AHVRPNTSharpCutoff
open PLSIAxiomatic
open PoissonLelongTopLevel
open SoftATierAHVRPNTPrimeWindowSatakeGramReduction
open SoftATierCharacterwiseAHVRPNTPrimeWindowClosure

/-!
# Characterwise AHVRPNT prime-window closure audit

The characterwise endpoint and prime-window reduction are explicit arguments.
The generic constructor must not depend on the separately admitted
`AHVRPNTSharpCutoff.ahvrpntUnconditional` constant.
-/

example
    (E : CharacterwiseSharpAHVRPNTEndpoint) :
    AHVRPNT_UNCONDITIONAL :=
  SHARP_RECONSTRUCTION_OF_CHARACTERWISE_ENDPOINT E

example
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    FormalProperties C :=
  formalProperties E C P

example
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    MasterConclusions C ∧
      (RAMANUJAN_GL C.satake → MasterConclusions C) :=
  SOFT_A_TIER_CHARACTERWISE_AHVRPNT_PRIME_WINDOW_CLOSURE E C P

#print axioms LanglandsAssembly.AHVRPNTATierToSharp.AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT
#print axioms LanglandsAssembly.SoftATierCharacterwiseAHVRPNTPrimeWindowClosure.SHARP_RECONSTRUCTION_OF_CHARACTERWISE_ENDPOINT
#print axioms LanglandsAssembly.SoftATierCharacterwiseAHVRPNTPrimeWindowClosure.formalProperties
#print axioms LanglandsAssembly.SoftATierCharacterwiseAHVRPNTPrimeWindowClosure.SOFT_A_TIER_CHARACTERWISE_AHVRPNT_PRIME_WINDOW_CLOSURE

end LanglandsAssembly
