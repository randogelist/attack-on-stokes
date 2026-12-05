import LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIPositiveSatakeGramReduction
open SoftATierAHVRPNTPrimeWindowSatakeGramReduction
open AHVRPNTSharpCutoff

/-!
# AHVRPNT prime-window Satake Gram audit

The prime-window and epsilon-form reductions are ordinary theorem arguments.
No selected inhabitant is asserted. The audit keeps the generic squeeze theorem,
the singleton specialization, the literal sharp-cutoff replacement atlas, and
the Ramanujan reconstruction of the master conclusion bundle separately visible.
-/

/-- A prime-window reduction always has an epsilon-form normal form. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (P : PrimeWindowPositiveCayleySatakeGramReduction A F S) :
    AsymptoticPositiveCayleySatakeGramReduction A F S :=
  asymptoticReductionOfPrimeWindow A F S P

/-- The earlier one-place positive reduction is a singleton prime window. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    PrimeWindowPositiveCayleySatakeGramReduction A F S :=
  primeWindowReductionOfPositiveReduction A F S R

/-- The epsilon-form reduction is sufficient for the reverse Ramanujan route. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (R : AsymptoticPositiveCayleySatakeGramReduction A F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_ASYMPTOTIC_SATAKE_GRAM_REDUCTION
    A F S R

/-- A literal sharp-cutoff package plus a prime-window reduction gives the
GrandRH/Ramanujan equivalence. -/
example
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    GRAND_RH_PLUS sharpLanglandsFamily ↔ RAMANUJAN_GL C.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_PRIME_WINDOW_REDUCTION C P

/-- The full literal sharp-cutoff replacement atlas. -/
example
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake) :
    SharpCutoffPrimeWindowReplacementAtlas C :=
  sharpCutoffPrimeWindowReplacementAtlas C P

/-- Ramanujan may replace the AHVRPNT anchor after the prime-window reduction
has been supplied. -/
example
    (C : SharpCutoffMasterConditions)
    [DecidableEq C.Place]
    (P : PrimeWindowPositiveCayleySatakeGramReduction
      sharpCayleyIdentities sharpLanglandsFamily C.satake)
    (h : RAMANUJAN_GL C.satake) :
    MasterConclusions C :=
  masterConclusionsOfRamanujan C P h

#print axioms LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction.asymptoticReductionOfPrimeWindow
#print axioms LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction.primeWindowReductionOfPositiveReduction
#print axioms LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction.RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_ASYMPTOTIC_SATAKE_GRAM_REDUCTION
#print axioms LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction.GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_PRIME_WINDOW_REDUCTION
#print axioms LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction.sharpCutoffPrimeWindowReplacementAtlas
#print axioms LanglandsAssembly.SoftATierAHVRPNTPrimeWindowSatakeGramReduction.masterConclusionsOfRamanujan

end LanglandsAssembly
