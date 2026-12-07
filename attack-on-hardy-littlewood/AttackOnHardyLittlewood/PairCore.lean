/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

/-!
# Fixed-gap Hardy--Littlewood B contract

This module records a proposition-level B-Tier spine for every fixed positive
even gap.  It deliberately separates the unresolved two-point analytic input
from the exact receiving and equivalence bridges.

No declaration in this file asserts the Riemann hypothesis, a zeta-ratios
formula, a logarithmic-derivative Gram estimate, or a prime-pair asymptotic.
-/

namespace AttackOnHardyLittlewood

/-- A fixed positive even gap, represented as `2 * half`. -/
structure FixedEvenGap where
  half : Nat
  half_pos : 0 < half

namespace FixedEvenGap

/-- The actual even difference represented by the gap. -/
def value (gap : FixedEvenGap) : Nat :=
  2 * gap.half

end FixedEvenGap

/--
The named mathematical statements in the fixed-gap Hardy--Littlewood spine.

The intended meanings are:

* `weightedHardyLittlewood gap`: the von Mangoldt correlation has main term
  `S(h) * x` for `h = gap.value`;
* `primePairHardyLittlewood gap`: the corresponding prime-pair counting
  asymptotic;
* `bandLimitedGram gap`: the two positive Fourier selectors isolate gap `h`;
* `chebyshevCurvature gap`: the second finite difference of the truncated
  Chebyshev increment energy has the Hardy--Littlewood main term;
* `finiteToeplitzGram`: every fixed finite prime-correlation Gram section
  converges after diagonal renormalization;
* `renormalizedRamanujanGram`: those finite sections equal the renormalized
  Ramanujan pure-point Gram model.
-/
structure PairStatements where
  riemannHypothesis : Prop
  uniformLogDerivativeGram : Prop
  weightedHardyLittlewood : FixedEvenGap → Prop
  primePairHardyLittlewood : FixedEvenGap → Prop
  bandLimitedGram : FixedEvenGap → Prop
  chebyshevCurvature : FixedEvenGap → Prop
  finiteToeplitzGram : Prop
  renormalizedRamanujanGram : Prop

namespace PairStatements

/-- Hardy--Littlewood weighted correlation for every fixed positive even gap. -/
def AllWeighted (statements : PairStatements) : Prop :=
  ∀ gap, statements.weightedHardyLittlewood gap

/-- Prime-pair asymptotic for every fixed positive even gap. -/
def AllPrimePairs (statements : PairStatements) : Prop :=
  ∀ gap, statements.primePairHardyLittlewood gap

/-- Band-limited Gram formulation for every fixed positive even gap. -/
def AllBandLimited (statements : PairStatements) : Prop :=
  ∀ gap, statements.bandLimitedGram gap

/-- Chebyshev-energy curvature formulation for every fixed positive even gap. -/
def AllCurvature (statements : PairStatements) : Prop :=
  ∀ gap, statements.chebyshevCurvature gap

end PairStatements

/--
The exact bridge package surrounding the one unresolved analytic input.

An inhabitant must supply the classical receiving argument from RH plus the
uniform logarithmic-derivative Gram package, the removal of prime powers and
weights, and the four proposition-level equivalence ribs.  The structure does
not supply proofs of either analytical premise.
-/
structure PairBridgeSpine (statements : PairStatements) where
  logDerivativeReceiver :
    statements.riemannHypothesis →
    statements.uniformLogDerivativeGram →
    PairStatements.AllWeighted statements
  weightedPrimePair :
    ∀ gap,
      statements.weightedHardyLittlewood gap ↔
      statements.primePairHardyLittlewood gap
  toeplitzEquivalence :
    PairStatements.AllWeighted statements ↔
    statements.finiteToeplitzGram
  bandLimitedEquivalence :
    PairStatements.AllWeighted statements ↔
    PairStatements.AllBandLimited statements
  curvatureEquivalence :
    PairStatements.AllWeighted statements ↔
    PairStatements.AllCurvature statements
  ramanujanEquivalence :
    PairStatements.AllWeighted statements ↔
    statements.renormalizedRamanujanGram

/--
The AHVRPNT-facing interface.

`twoPointInput` is intentionally separate from `ahvrpnt`: fixed-test or
one-point reconstruction does not by itself provide the moving quadratic Gram
estimate.  An inhabitant must expose both the AHVRPNT-to-RH closure and the
additional two-point bridge.
-/
structure AHVRPairInterface (statements : PairStatements) where
  ahvrpnt : Prop
  twoPointInput : Prop
  rhClosure : ahvrpnt → statements.riemannHypothesis
  gramClosure :
    ahvrpnt →
    twoPointInput →
    statements.uniformLogDerivativeGram

end AttackOnHardyLittlewood
