import AttackOnHardyLittlewood.Audit

/-!
# Fixed-gap Hardy--Littlewood AX/WX prebuild work check

This target combines the fully named conditional formal closure, the eleven-
component closure, the Chebyshev-reduced closure, the direct
`AX_RH`/`WX_PAIR_LOGDERIV_GRAM` receiver, the five-component Gram receiver, the
equivalence atlas, and both `AX_AHVRPNT`/`WX_TWO_POINT_INPUT` routes. Success
checks only proposition-level wiring.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the AX/WX-named B-Tier native work check. -/
theorem HARDY_LITTLEWOOD_PAIR_B_TIER_PREBUILD_READY :
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    (PairStatements.AllPrimePairs pairPrebuildStatements ↔
      pairPrebuildStatements.finiteToeplitzGram) ∧
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    PairStatements.AllPrimePairs pairPrebuildStatements := by
  constructor
  · exact PAIR_PREBUILD_CONDITIONAL_FORMAL_CLOSURE
  constructor
  · exact PAIR_PREBUILD_FULLY_DECOMPOSED_CONDITIONAL_FORMAL_CLOSURE
  constructor
  · exact PAIR_PREBUILD_CHEBYSHEV_REDUCED_CONDITIONAL_FORMAL_CLOSURE
  constructor
  · exact PAIR_PREBUILD_AX_WX_DIRECT_RECEIVER
  constructor
  · exact PAIR_PREBUILD_COMPONENT_RECEIVER
  constructor
  · exact
      (HARDY_LITTLEWOOD_PAIR_IFF_FINITE_TOEPLITZ_GRAM
        pairPrebuildStatements pairPrebuildSpine)
  constructor
  · exact PAIR_PREBUILD_AHVR_RECEIVER
  · exact PAIR_PREBUILD_AHVR_COMPONENT_RECEIVER

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_B_TIER_PREBUILD_READY

end AttackOnHardyLittlewood
