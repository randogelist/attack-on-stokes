import LanglandsAssembly.AHVRPNTATierToSharp
import LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierCharacterwiseAHVRPNTPrimeWindowClosure

open AHVRPNTATierToSharp
open AHVRPNTSharpCutoff
open PLSIAxiomatic
open PoissonLelongTopLevel
open SoftATierAHVRPNTPrimeWindowSatakeGramReduction

/-!
# Characterwise A-Tierable AHVRPNT plus prime-window Gram closure

The literal sharp-cutoff master previously used the separately admitted
`ahvrpntUnconditional` endpoint.  The characterwise adapter proves that endpoint
from a family of registered `PrincipalAHVRPNT` objects once their prime and zero
statistics are identified with the literal character-wise formulas.

This module combines that adapter with the prime-window positive Satake Gram
reduction.  There are then two visible routes into the same master consequence
bundle:

* characterwise registered AHVRPNT reconstruction;
* finite-place Ramanujan, through the prime-window positive Gram reduction.

The module does not identify those two input propositions and asserts no
inhabitant of either interface.
-/

/-- The combined proof-carrying investigation object. -/
structure FormalProperties
    (C : SharpCutoffMasterConditions) where
  sharpReconstruction : AHVRPNT_UNCONDITIONAL
  masterFromCharacterwiseAHVRPNT : MasterConclusions C
  replacementAtlas : SharpCutoffPrimeWindowReplacementAtlas C
  masterFromRamanujan : RAMANUJAN_GL C.satake → MasterConclusions C

/-- Construct the combined closure without using the separately admitted
`ahvrpntUnconditional` axiom. -/
def formalProperties
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    FormalProperties C := by
  have hSharp : AHVRPNT_UNCONDITIONAL :=
    AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT E
  exact
    { sharpReconstruction := hSharp
      masterFromCharacterwiseAHVRPNT :=
        AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE C hSharp
      replacementAtlas :=
        sharpCutoffPrimeWindowReplacementAtlas C P
      masterFromRamanujan :=
        masterConclusionsOfRamanujan C P }

/-- Proposition-level capstone: characterwise registered reconstruction closes
the literal master, while Ramanujan is a replacement anchor for the same bundle. -/
theorem SOFT_A_TIER_CHARACTERWISE_AHVRPNT_PRIME_WINDOW_CLOSURE
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    MasterConclusions C ∧
      (RAMANUJAN_GL C.satake → MasterConclusions C) := by
  let R := formalProperties E C P
  exact ⟨R.masterFromCharacterwiseAHVRPNT, R.masterFromRamanujan⟩

/-- The exact endpoint bridge needed to remove the standalone sharp-cutoff axiom. -/
theorem SHARP_RECONSTRUCTION_OF_CHARACTERWISE_ENDPOINT
    (E : CharacterwiseSharpAHVRPNTEndpoint) :
    AHVRPNT_UNCONDITIONAL :=
  AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT E

end SoftATierCharacterwiseAHVRPNTPrimeWindowClosure
end LanglandsAssembly
