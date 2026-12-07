import AttackOnHardyLittlewood.PairCore

/-!
# Fixed-gap Hardy--Littlewood B endpoints

These declarations assemble the proposition-level spine without introducing
axioms. Accepted A-Tier inputs use the `AX_*` prefix and unresolved work inputs
use the `WX_*` prefix.
-/

namespace AttackOnHardyLittlewood

/-- Weighted and prime-pair formulations agree for all fixed even gaps. -/
theorem ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS
    (statements : PairStatements)
    (spine : PairBridgeSpine statements) :
    PairStatements.AllWeighted statements ↔
      PairStatements.AllPrimePairs statements := by
  constructor
  · intro h gap
    exact (spine.weightedPrimePair gap).mp (h gap)
  · intro h gap
    exact (spine.weightedPrimePair gap).mpr (h gap)

/--
All fixed positive even-gap Hardy--Littlewood asymptotics from the accepted
A-Tier RH input and the unresolved logarithmic-derivative Gram work input.
-/
theorem HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (hAX_RH : statements.riemannHypothesis)
    (hWX_PAIR_LOGDERIV_GRAM : statements.uniformLogDerivativeGram) :
    PairStatements.AllPrimePairs statements := by
  exact (ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS statements spine).mp
    (spine.logDerivativeReceiver hAX_RH hWX_PAIR_LOGDERIV_GRAM)

/-- Canonical AX/WX-named direct conditional closure. -/
theorem AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (inputs : PairAxiomInputs statements) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements spine
    inputs.AX_RH inputs.WX_PAIR_LOGDERIV_GRAM

/-- Every-fixed-gap Hardy--Littlewood is equivalent to finite Toeplitz Gram convergence. -/
theorem HARDY_LITTLEWOOD_PAIR_IFF_FINITE_TOEPLITZ_GRAM
    (statements : PairStatements)
    (spine : PairBridgeSpine statements) :
    PairStatements.AllPrimePairs statements ↔
      statements.finiteToeplitzGram :=
  (ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS statements spine).symm.trans
    spine.toeplitzEquivalence

/-- Every-fixed-gap Hardy--Littlewood is equivalent to the band-limited selectors. -/
theorem HARDY_LITTLEWOOD_PAIR_IFF_BANDLIMITED_GRAM
    (statements : PairStatements)
    (spine : PairBridgeSpine statements) :
    PairStatements.AllPrimePairs statements ↔
      PairStatements.AllBandLimited statements :=
  (ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS statements spine).symm.trans
    spine.bandLimitedEquivalence

/-- Every-fixed-gap Hardy--Littlewood is equivalent to Chebyshev-energy curvature. -/
theorem HARDY_LITTLEWOOD_PAIR_IFF_CHEBYSHEV_CURVATURE
    (statements : PairStatements)
    (spine : PairBridgeSpine statements) :
    PairStatements.AllPrimePairs statements ↔
      PairStatements.AllCurvature statements :=
  (ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS statements spine).symm.trans
    spine.curvatureEquivalence

/-- Every-fixed-gap Hardy--Littlewood is equivalent to the Ramanujan Gram model. -/
theorem HARDY_LITTLEWOOD_PAIR_IFF_RENORMALIZED_RAMANUJAN_GRAM
    (statements : PairStatements)
    (spine : PairBridgeSpine statements) :
    PairStatements.AllPrimePairs statements ↔
      statements.renormalizedRamanujanGram :=
  (ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS statements spine).symm.trans
    spine.ramanujanEquivalence

/-- The four-rib fixed-gap equivalence atlas. -/
theorem HARDY_LITTLEWOOD_PAIR_EQUIVALENCE_ATLAS
    (statements : PairStatements)
    (spine : PairBridgeSpine statements) :
    (PairStatements.AllPrimePairs statements ↔
      statements.finiteToeplitzGram) ∧
    (PairStatements.AllPrimePairs statements ↔
      PairStatements.AllBandLimited statements) ∧
    (PairStatements.AllPrimePairs statements ↔
      PairStatements.AllCurvature statements) ∧
    (PairStatements.AllPrimePairs statements ↔
      statements.renormalizedRamanujanGram) := by
  constructor
  · exact HARDY_LITTLEWOOD_PAIR_IFF_FINITE_TOEPLITZ_GRAM statements spine
  constructor
  · exact HARDY_LITTLEWOOD_PAIR_IFF_BANDLIMITED_GRAM statements spine
  constructor
  · exact HARDY_LITTLEWOOD_PAIR_IFF_CHEBYSHEV_CURVATURE statements spine
  · exact HARDY_LITTLEWOOD_PAIR_IFF_RENORMALIZED_RAMANUJAN_GRAM statements spine

/--
AHVRPNT-facing closure. `AX_AHVRPNT` is accepted at A-Tier;
`WX_TWO_POINT_INPUT` remains a work axiom and is not inferred from AHVRPNT.
-/
theorem AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (interface : AHVRPairInterface statements)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWX_TWO_POINT_INPUT : interface.WX_TWO_POINT_INPUT) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements spine
    (interface.rhClosure hAX_AHVRPNT)
    (interface.gramClosure hAX_AHVRPNT hWX_TWO_POINT_INPUT)

/-- Canonical AX/WX-named AHVRPNT conditional closure. -/
theorem AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (interface : AHVRPairInterface statements)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWX_TWO_POINT_INPUT : interface.WX_TWO_POINT_INPUT) :
    PairStatements.AllPrimePairs statements :=
  AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED statements spine interface
    hAX_AHVRPNT hWX_TWO_POINT_INPUT

end AttackOnHardyLittlewood
