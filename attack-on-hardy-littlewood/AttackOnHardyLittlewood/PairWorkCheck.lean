import AttackOnHardyLittlewood.Audit

/-!
# Fixed-gap Hardy--Littlewood B-Tier prebuild work check

This module is the exact native work-check target for the proposition-level
prebuild.  It combines the direct receiver, decomposed analytic receiver,
equivalence atlas, and both AHVRPNT-facing receivers in one declaration.

A successful build checks only the logical assembly and its synthetic closed
model.  It does not inhabit any prime-correlation, RH, zeta-ratios, or
logarithmic-derivative research proposition.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the B-Tier proposition-level native work check. -/
theorem HARDY_LITTLEWOOD_PAIR_B_TIER_PREBUILD_READY :
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    (PairStatements.AllPrimePairs pairPrebuildStatements ↔
      pairPrebuildStatements.finiteToeplitzGram) ∧
    PairStatements.AllPrimePairs pairPrebuildStatements ∧
    PairStatements.AllPrimePairs pairPrebuildStatements := by
  constructor
  · exact PAIR_PREBUILD_DIRECT_RECEIVER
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
