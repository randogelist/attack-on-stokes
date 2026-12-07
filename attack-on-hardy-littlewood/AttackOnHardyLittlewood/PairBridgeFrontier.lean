import AttackOnHardyLittlewood.PairFrontier

/-!
# Decomposed bridge frontier for fixed-gap Hardy--Littlewood

The earlier conditional closure names the whole receiving package as
`WX_PAIR_BRIDGE_SPINE`. This module splits that package into six auditable work
inputs. No component is asserted here; an inhabitant must supply each one.
-/

namespace AttackOnHardyLittlewood

/--
The literal bridge obligations that remain after the RH and pair-Gram inputs.

Each field is named `WX_*` because its mathematical realization over the actual
von Mangoldt function, zeta function, singular series, selectors, and finite
matrices still requires work.
-/
structure PairBridgeWorkInputs (statements : PairStatements) where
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
  WX_CHEBYSHEV_CURVATURE_EQUIVALENCE :
    PairStatements.AllWeighted statements ↔
    PairStatements.AllCurvature statements
  WX_RAMANUJAN_GRAM_EQUIVALENCE :
    PairStatements.AllWeighted statements ↔
    statements.renormalizedRamanujanGram

/-- Assemble the compatibility bridge spine from its six named work inputs. -/
theorem WX_PAIR_BRIDGE_SPINE_OF_COMPONENTS
    (statements : PairStatements)
    (work : PairBridgeWorkInputs statements) :
    PairBridgeSpine statements where
  logDerivativeReceiver := work.WX_LOGDERIV_TO_WEIGHTED
  weightedPrimePair := work.WX_WEIGHTED_PRIME_PAIR
  toeplitzEquivalence := work.WX_TOEPLITZ_EQUIVALENCE
  bandLimitedEquivalence := work.WX_BANDLIMITED_EQUIVALENCE
  curvatureEquivalence := work.WX_CHEBYSHEV_CURVATURE_EQUIVALENCE
  ramanujanEquivalence := work.WX_RAMANUJAN_GRAM_EQUIVALENCE

end AttackOnHardyLittlewood
