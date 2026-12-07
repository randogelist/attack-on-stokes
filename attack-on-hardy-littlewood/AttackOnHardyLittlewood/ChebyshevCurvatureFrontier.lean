import AttackOnHardyLittlewood.ChebyshevShell
import AttackOnHardyLittlewood.PairBridgeFrontier

/-!
# Remaining Chebyshev-curvature work frontier

The finite triangular-kernel curvature, orientation decomposition, finite
Fubini theorem, and cutoff shifted-correlation reindexing are theoremic in
`ChebyshevCurvature.lean` and `ChebyshevShell.lean`.

This module retains only the work still needed to realize the abstract
Chebyshev-curvature proposition for the actual von Mangoldt coefficients and
continuous increment energy.
-/

namespace AttackOnHardyLittlewood

/--
The four remaining Chebyshev-curvature obligations after the finite algebra.

* `WX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT` lifts the finite natural-weight
  identity to the coefficient domain used for the literal von Mangoldt model;
* `WX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION` identifies the continuous
  increment-energy integral with the finite triangular-kernel sum;
* `WX_CHEBYSHEV_CUTOFF_ALIGNMENT` matches the package cutoff conventions with
  the exact finite shifted correlation;
* `WX_CHEBYSHEV_ASYMPTOTIC_TRANSFER` transports the exact finite identity to
  the normalized asymptotic propositions.
-/
structure ChebyshevCurvatureRemainingWork
    (statements : PairStatements) where
  WX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT : Prop
  WX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION : Prop
  WX_CHEBYSHEV_CUTOFF_ALIGNMENT : Prop
  WX_CHEBYSHEV_ASYMPTOTIC_TRANSFER : Prop
  hWX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT :
    WX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT
  hWX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION :
    WX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION
  hWX_CHEBYSHEV_CUTOFF_ALIGNMENT :
    WX_CHEBYSHEV_CUTOFF_ALIGNMENT
  hWX_CHEBYSHEV_ASYMPTOTIC_TRANSFER :
    WX_CHEBYSHEV_ASYMPTOTIC_TRANSFER
  assemble :
    WX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT →
    WX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION →
    WX_CHEBYSHEV_CUTOFF_ALIGNMENT →
    WX_CHEBYSHEV_ASYMPTOTIC_TRANSFER →
    (PairStatements.AllWeighted statements ↔
      PairStatements.AllCurvature statements)

/-- Assemble the remaining Chebyshev-curvature equivalence provider. -/
theorem WX_CHEBYSHEV_CURVATURE_EQUIVALENCE_OF_REMAINING_WORK
    (statements : PairStatements)
    (work : ChebyshevCurvatureRemainingWork statements) :
    PairStatements.AllWeighted statements ↔
      PairStatements.AllCurvature statements :=
  work.assemble
    work.hWX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT
    work.hWX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION
    work.hWX_CHEBYSHEV_CUTOFF_ALIGNMENT
    work.hWX_CHEBYSHEV_ASYMPTOTIC_TRANSFER

/--
Bridge inputs with the Chebyshev rib reduced to its four remaining obligations.
The already proved finite identities are not fields of this structure.
-/
structure PairBridgeReducedWorkInputs (statements : PairStatements) where
  WX_LOGDERIV_TO_WEIGHTED :
    statements.riemannHypothesis →
    statements.uniformLogDerivativeGram →
    PairStatements.AllWeighted statements
  WX_WEIGHTED_PRIME_PAIR :
    ∀ gap,
      statements.weightedHardyLittlewood gap ↔
      statements.primePairHardyLittlewood gap
  WX_TOEPLITZ_EQUIVALENCE :
    PairStatements.AllWeighted statements ↔
    statements.finiteToeplitzGram
  WX_BANDLIMITED_EQUIVALENCE :
    PairStatements.AllWeighted statements ↔
    PairStatements.AllBandLimited statements
  WX_CHEBYSHEV_REMAINING :
    ChebyshevCurvatureRemainingWork statements
  WX_RAMANUJAN_GRAM_EQUIVALENCE :
    PairStatements.AllWeighted statements ↔
    statements.renormalizedRamanujanGram

/-- Assemble the bridge spine from the reduced work frontier. -/
theorem WX_PAIR_BRIDGE_SPINE_OF_REDUCED_COMPONENTS
    (statements : PairStatements)
    (work : PairBridgeReducedWorkInputs statements) :
    PairBridgeSpine statements where
  logDerivativeReceiver := work.WX_LOGDERIV_TO_WEIGHTED
  weightedPrimePair := work.WX_WEIGHTED_PRIME_PAIR
  toeplitzEquivalence := work.WX_TOEPLITZ_EQUIVALENCE
  bandLimitedEquivalence := work.WX_BANDLIMITED_EQUIVALENCE
  curvatureEquivalence :=
    WX_CHEBYSHEV_CURVATURE_EQUIVALENCE_OF_REMAINING_WORK
      statements work.WX_CHEBYSHEV_REMAINING
  ramanujanEquivalence := work.WX_RAMANUJAN_GRAM_EQUIVALENCE

end AttackOnHardyLittlewood
