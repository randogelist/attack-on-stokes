import AttackOnHardyLittlewood.PairCore

/-!
# Fixed-gap Hardy--Littlewood B endpoints

These declarations assemble the proposition-level spine without introducing
axioms.  Every research assumption remains an explicit argument or a field of
the supplied bridge structures.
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
All fixed positive even-gap Hardy--Littlewood asymptotics from RH and the
uniform logarithmic-derivative Gram package.
-/
theorem HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (hRH : statements.riemannHypothesis)
    (hGram : statements.uniformLogDerivativeGram) :
    PairStatements.AllPrimePairs statements := by
  exact (ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS statements spine).mp
    (spine.logDerivativeReceiver hRH hGram)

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
AHVRPNT-facing closure.  The theorem requires a separate two-point input; it
does not promote fixed-test AHVRPNT reconstruction into a quadratic correlation
estimate.
-/
theorem AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (interface : AHVRPairInterface statements)
    (hAHVRPNT : interface.ahvrpnt)
    (hTwoPoint : interface.twoPointInput) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements spine
    (interface.rhClosure hAHVRPNT)
    (interface.gramClosure hAHVRPNT hTwoPoint)

end AttackOnHardyLittlewood
