import AttackOnHardyLittlewood.ChebyshevCurvatureFrontier
import AttackOnHardyLittlewood.ConditionalClosure

/-!
# Chebyshev-reduced conditional formal closure

This front door combines the five pair-Gram work components with the bridge
frontier in which the Chebyshev finite algebra has already been discharged.
Only four Chebyshev analytic-transfer obligations remain.
-/

namespace AttackOnHardyLittlewood

/--
The strongest current proposition-level closure input bundle.

The pair-Gram side contributes five named work components. The bridge side
contains the five other bridge providers plus the four remaining Chebyshev
transfer obligations; the finite curvature and shell identities are theoremic.
-/
structure PairChebyshevReducedClosureInputs
    (statements : PairStatements) where
  AX_RH : statements.riemannHypothesis
  WX_PAIR_LOGDERIV_COMPONENTS : PairLogDerivativeComponents statements
  WX_PAIR_BRIDGE_REDUCED_COMPONENTS :
    PairBridgeReducedWorkInputs statements

/--
Conditional formal closure after removing the finite Chebyshev algebra from the
work frontier.
-/
theorem HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_CHEBYSHEV_REDUCED
    (statements : PairStatements)
    (inputs : PairChebyshevReducedClosureInputs statements) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS statements
    (WX_PAIR_BRIDGE_SPINE_OF_REDUCED_COMPONENTS statements
      inputs.WX_PAIR_BRIDGE_REDUCED_COMPONENTS)
    inputs.WX_PAIR_LOGDERIV_COMPONENTS inputs.AX_RH

end AttackOnHardyLittlewood
