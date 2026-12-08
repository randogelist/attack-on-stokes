import MasterPackage.AffineLargePrimeFactorFormulaV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-2A0 audit — UNCOMPILED

This audit isolates the exact large-prime Euler-factor formula and the two
strict-positivity facts used before all quantitative local-factor estimates.
The retained numerator proof installs its finite-filter classical instance
locally.

It imports neither V32 nor V33 and carries no native work-pass, certification,
database-admission, or binary-publication claim.
-/

#check MasterPackage.AffineLargePrimeFactorFormulaV34.singularFactor_eq_card_formula_of_large_prime
#check MasterPackage.AffineLargePrimeFactorFormulaV34.largePrimeFactorDenominator_pos
#check MasterPackage.AffineLargePrimeFactorFormulaV34.primeFactorNumerator_pos

#print axioms MasterPackage.AffineLargePrimeFactorFormulaV34.singularFactor_eq_card_formula_of_large_prime
#print axioms MasterPackage.AffineLargePrimeFactorFormulaV34.largePrimeFactorDenominator_pos
#print axioms MasterPackage.AffineLargePrimeFactorFormulaV34.primeFactorNumerator_pos
