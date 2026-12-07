import AttackOnHardyLittlewood.ChebyshevReducedClosure

/-!
# Closed prebuild model for the fixed-gap Hardy--Littlewood spine

This module gives a completely inhabited synthetic model of every proposition,
AX input, WX input, analytic component, and bridge in the B-Tier pair spine. It
is not a mathematical model of prime correlations. Its role is to force native
elaboration through all receiver paths without asserting a research result.
-/

namespace AttackOnHardyLittlewood

/-- A closed synthetic statement family used only by the prebuild target. -/
def pairPrebuildStatements : PairStatements where
  riemannHypothesis := True
  uniformLogDerivativeGram := True
  weightedHardyLittlewood := fun _ => True
  primePairHardyLittlewood := fun _ => True
  bandLimitedGram := fun _ => True
  chebyshevCurvature := fun _ => True
  finiteToeplitzGram := True
  renormalizedRamanujanGram := True

/-- Synthetic witnesses for `AX_RH` and `WX_PAIR_LOGDERIV_GRAM`. -/
theorem pairPrebuildAXWXInputs : PairAxiomInputs pairPrebuildStatements where
  AX_RH := True.intro
  WX_PAIR_LOGDERIV_GRAM := True.intro

/-- Every bridge in the abstract pair spine, instantiated by tautologies. -/
theorem pairPrebuildSpine : PairBridgeSpine pairPrebuildStatements where
  logDerivativeReceiver := by
    intro _ _
    intro _
    trivial
  weightedPrimePair := by
    intro _
    constructor <;> intro _ <;> trivial
  toeplitzEquivalence := by
    constructor
    · intro _
      trivial
    · intro _ _
      trivial
  bandLimitedEquivalence := by
    constructor
    · intro _ _
      trivial
    · intro _ _
      trivial
  curvatureEquivalence := by
    constructor
    · intro _ _
      trivial
    · intro _ _
      trivial
  ramanujanEquivalence := by
    constructor
    · intro _
      trivial
    · intro _ _
      trivial

/-- The same synthetic bridge exposed as six separately named WX inputs. -/
theorem pairPrebuildBridgeWorkInputs :
    PairBridgeWorkInputs pairPrebuildStatements where
  WX_LOGDERIV_TO_WEIGHTED := pairPrebuildSpine.logDerivativeReceiver
  WX_WEIGHTED_PRIME_PAIR := pairPrebuildSpine.weightedPrimePair
  WX_TOEPLITZ_EQUIVALENCE := pairPrebuildSpine.toeplitzEquivalence
  WX_BANDLIMITED_EQUIVALENCE := pairPrebuildSpine.bandLimitedEquivalence
  WX_CHEBYSHEV_CURVATURE_EQUIVALENCE :=
    pairPrebuildSpine.curvatureEquivalence
  WX_RAMANUJAN_GRAM_EQUIVALENCE := pairPrebuildSpine.ramanujanEquivalence

/-- Closed four-component remainder after the finite Chebyshev theorems. -/
def pairPrebuildChebyshevRemainingWork :
    ChebyshevCurvatureRemainingWork pairPrebuildStatements where
  WX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT := True
  WX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION := True
  WX_CHEBYSHEV_CUTOFF_ALIGNMENT := True
  WX_CHEBYSHEV_ASYMPTOTIC_TRANSFER := True
  hWX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT := True.intro
  hWX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION := True.intro
  hWX_CHEBYSHEV_CUTOFF_ALIGNMENT := True.intro
  hWX_CHEBYSHEV_ASYMPTOTIC_TRANSFER := True.intro
  assemble := by
    intro _ _ _ _
    constructor <;> intro _ <;> trivial

/-- Closed bridge inputs using only the remaining Chebyshev work package. -/
def pairPrebuildReducedBridgeWorkInputs :
    PairBridgeReducedWorkInputs pairPrebuildStatements where
  WX_LOGDERIV_TO_WEIGHTED := pairPrebuildSpine.logDerivativeReceiver
  WX_WEIGHTED_PRIME_PAIR := pairPrebuildSpine.weightedPrimePair
  WX_TOEPLITZ_EQUIVALENCE := pairPrebuildSpine.toeplitzEquivalence
  WX_BANDLIMITED_EQUIVALENCE := pairPrebuildSpine.bandLimitedEquivalence
  WX_CHEBYSHEV_REMAINING := pairPrebuildChebyshevRemainingWork
  WX_RAMANUJAN_GRAM_EQUIVALENCE := pairPrebuildSpine.ramanujanEquivalence

/-- Closed named inputs, including `WX_PAIR_BRIDGE_SPINE`. -/
theorem pairPrebuildConditionalClosureInputs :
    PairConditionalClosureInputs pairPrebuildStatements where
  AX_RH := True.intro
  WX_PAIR_LOGDERIV_GRAM := True.intro
  WX_PAIR_BRIDGE_SPINE := pairPrebuildSpine

/-- Closed five-component realization of the WX logarithmic-derivative frontier. -/
def pairPrebuildComponents :
    PairLogDerivativeComponents pairPrebuildStatements where
  WX_SHIFT_BOX_UNIFORMITY := True
  WX_DIAGONAL_IDENTIFICATION := True
  WX_SINGULAR_SERIES_IDENTIFICATION := True
  WX_MOVING_MELLIN_CONTROL := True
  WX_SUBCRITICAL_ERROR := True
  hWX_SHIFT_BOX_UNIFORMITY := True.intro
  hWX_DIAGONAL_IDENTIFICATION := True.intro
  hWX_SINGULAR_SERIES_IDENTIFICATION := True.intro
  hWX_MOVING_MELLIN_CONTROL := True.intro
  hWX_SUBCRITICAL_ERROR := True.intro
  assemble := by
    intro _ _ _ _ _
    trivial

/-- Closed all-component input bundle for the strongest conditional front door. -/
def pairPrebuildFullyDecomposedClosureInputs :
    PairFullyDecomposedClosureInputs pairPrebuildStatements where
  AX_RH := True.intro
  WX_PAIR_LOGDERIV_COMPONENTS := pairPrebuildComponents
  WX_PAIR_BRIDGE_COMPONENTS := pairPrebuildBridgeWorkInputs

/-- Closed inputs for the Chebyshev-reduced conditional front door. -/
def pairPrebuildChebyshevReducedClosureInputs :
    PairChebyshevReducedClosureInputs pairPrebuildStatements where
  AX_RH := True.intro
  WX_PAIR_LOGDERIV_COMPONENTS := pairPrebuildComponents
  WX_PAIR_BRIDGE_REDUCED_COMPONENTS := pairPrebuildReducedBridgeWorkInputs

/-- Closed `AX_AHVRPNT`/`WX_TWO_POINT_INPUT` interface. -/
def pairPrebuildAHVRInterface : AHVRPairInterface pairPrebuildStatements where
  AX_AHVRPNT := True
  WX_TWO_POINT_INPUT := True
  rhClosure := by
    intro _
    trivial
  gramClosure := by
    intro _ _
    trivial

/-- Closed component interface exposing the five WX inputs separately. -/
def pairPrebuildAHVRComponentInterface :
    AHVRPairComponentInterface pairPrebuildStatements where
  AX_AHVRPNT := True
  WX_TWO_POINT_INPUT := True
  rhClosure := by
    intro _
    trivial
  componentsClosure := by
    intro _ _
    exact pairPrebuildComponents

/-- The fully named conditional formal closure is instantiated. -/
theorem PAIR_PREBUILD_CONDITIONAL_FORMAL_CLOSURE :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE
    pairPrebuildStatements pairPrebuildConditionalClosureInputs

/-- The eleven-component conditional closure is instantiated. -/
theorem PAIR_PREBUILD_FULLY_DECOMPOSED_CONDITIONAL_FORMAL_CLOSURE :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
    pairPrebuildStatements pairPrebuildFullyDecomposedClosureInputs

/-- The closure with finite Chebyshev algebra removed from WX is instantiated. -/
theorem PAIR_PREBUILD_CHEBYSHEV_REDUCED_CONDITIONAL_FORMAL_CLOSURE :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_CHEBYSHEV_REDUCED
    pairPrebuildStatements pairPrebuildChebyshevReducedClosureInputs

/-- Canonical AX/WX direct receiver is fully instantiated. -/
theorem PAIR_PREBUILD_AX_WX_DIRECT_RECEIVER :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  PAIR_PREBUILD_CONDITIONAL_FORMAL_CLOSURE

/-- Backward-compatible direct receiver name. -/
theorem PAIR_PREBUILD_DIRECT_RECEIVER :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  PAIR_PREBUILD_AX_WX_DIRECT_RECEIVER

/-- The decomposed five-component receiver is fully instantiated. -/
theorem PAIR_PREBUILD_COMPONENT_RECEIVER :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS
    pairPrebuildStatements pairPrebuildSpine pairPrebuildComponents
    pairPrebuildAXWXInputs.AX_RH

/-- The four equivalence ribs are fully instantiated together. -/
theorem PAIR_PREBUILD_EQUIVALENCE_ATLAS :
    (PairStatements.AllPrimePairs pairPrebuildStatements ↔
      pairPrebuildStatements.finiteToeplitzGram) ∧
    (PairStatements.AllPrimePairs pairPrebuildStatements ↔
      PairStatements.AllBandLimited pairPrebuildStatements) ∧
    (PairStatements.AllPrimePairs pairPrebuildStatements ↔
      PairStatements.AllCurvature pairPrebuildStatements) ∧
    (PairStatements.AllPrimePairs pairPrebuildStatements ↔
      pairPrebuildStatements.renormalizedRamanujanGram) :=
  HARDY_LITTLEWOOD_PAIR_EQUIVALENCE_ATLAS
    pairPrebuildStatements pairPrebuildSpine

/-- The `AX_AHVRPNT` plus `WX_TWO_POINT_INPUT` receiver is instantiated. -/
theorem PAIR_PREBUILD_AHVR_RECEIVER :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    pairPrebuildStatements pairPrebuildSpine pairPrebuildAHVRInterface
    True.intro True.intro

/-- The component-facing AX/WX receiver is instantiated. -/
theorem PAIR_PREBUILD_AHVR_COMPONENT_RECEIVER :
    PairStatements.AllPrimePairs pairPrebuildStatements :=
  AX_AHVRPNT_WX_COMPONENTS_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    pairPrebuildStatements pairPrebuildSpine
    pairPrebuildAHVRComponentInterface True.intro True.intro

end AttackOnHardyLittlewood
