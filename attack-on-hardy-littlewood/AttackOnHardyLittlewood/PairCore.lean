/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

/-!
# Fixed-gap Hardy--Littlewood B contract

This module records a proposition-level B-Tier spine for every fixed positive
even gap. It deliberately separates accepted A-Tier axiom inputs, named
`AX_*`, from unresolved work axioms, named `WX_*`, and from the exact receiving
and equivalence bridges.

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

These are propositions, not inhabitants. Accepted or work-required inhabitants
are named separately by `PairAxiomInputs` and the AHVR interfaces below.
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
Explicit conditional inputs for the direct fixed-gap receiver.

`AX_RH` is an accepted A-Tier axiom input. `WX_PAIR_LOGDERIV_GRAM` is an
unresolved work axiom. A compiler pass cannot promote the latter to `AX_*`.
-/
structure PairAxiomInputs (statements : PairStatements) where
  AX_RH : statements.riemannHypothesis
  WX_PAIR_LOGDERIV_GRAM : statements.uniformLogDerivativeGram

/--
The exact bridge package surrounding the one unresolved analytic input.

An inhabitant supplies the classical receiving argument from RH plus the
uniform logarithmic-derivative Gram package, the removal of prime powers and
weights, and the four proposition-level equivalence ribs. The structure does
not supply either axiom input.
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
The AHVRPNT-facing interface under the AX/WX naming convention.

`AX_AHVRPNT` is the accepted A-Tier axiom. `WX_TWO_POINT_INPUT` is the
unresolved second-order input. Fixed-test or one-point reconstruction does not
supply that work axiom automatically.
-/
structure AHVRPairInterface (statements : PairStatements) where
  AX_AHVRPNT : Prop
  WX_TWO_POINT_INPUT : Prop
  rhClosure : AX_AHVRPNT → statements.riemannHypothesis
  gramClosure :
    AX_AHVRPNT →
    WX_TWO_POINT_INPUT →
    statements.uniformLogDerivativeGram

end AttackOnHardyLittlewood
