import LanglandsAssembly.SoftATierSatakeGramReductionNormalization

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open PoissonLelongTopLevel
open SoftATierExactPLSISatakeGramEnergy
open SoftATierExactPLSIPositiveSatakeGramReduction
open SoftATierAHVRPNTPrimeWindowSatakeGramReduction
open SoftATierSatakeGramReductionNormalization

/-!
# Satake-Gram reduction normalization audit

This audit checks the logical normalization only.  It does not assert a selected
positive reduction, asymptotic reduction, prime-window reduction, or fixed
arithmetic scheme certificate.
-/

example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] (S : V → SatakeDatum) :
    Nonempty (PositiveCayleySatakeGramReduction A F S) ↔
      CayleyDefectNonnegativeOnZeros A F ∧
        SatakeGramEnergyCompleteness F S :=
  nonemptyPositiveReduction_iff_conditions A F S

example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] [DecidableEq V] (S : V → SatakeDatum) :
    Nonempty (AsymptoticPositiveCayleySatakeGramReduction A F S) ↔
      CayleyDefectNonnegativeOnZeros A F ∧
        SatakeGramEnergyCompleteness F S :=
  nonemptyAsymptoticReduction_iff_conditions A F S

example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [Nonempty V] [DecidableEq V] (S : V → SatakeDatum) :
    Nonempty (PrimeWindowPositiveCayleySatakeGramReduction A F S) ↔
      CayleyDefectNonnegativeOnZeros A F ∧
        SatakeGramEnergyCompleteness F S :=
  nonemptyPrimeWindowReduction_iff_conditions A F S

example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} [DecidableEq V] (S : V → SatakeDatum)
    (W : PrimeWindowScheme F V)
    (C : PrimeWindowSchemeCertificate A F S W) :
    PrimeWindowPositiveCayleySatakeGramReduction A F S :=
  primeWindowReductionOfSchemeCertificate A F S W C

#print axioms LanglandsAssembly.SoftATierSatakeGramReductionNormalization.positiveReductionOfConditions
#print axioms LanglandsAssembly.SoftATierSatakeGramReductionNormalization.nonemptyPositiveReduction_iff_conditions
#print axioms LanglandsAssembly.SoftATierSatakeGramReductionNormalization.conditionsOfAsymptoticReduction
#print axioms LanglandsAssembly.SoftATierSatakeGramReductionNormalization.nonemptyAsymptoticReduction_iff_conditions
#print axioms LanglandsAssembly.SoftATierSatakeGramReductionNormalization.nonemptyPrimeWindowReduction_iff_conditions
#print axioms LanglandsAssembly.SoftATierSatakeGramReductionNormalization.primeWindowReductionOfSchemeCertificate

end LanglandsAssembly
