import DirichletGRHArithmetic
import CompletedPairCayleyCoverage
import Mathlib.Analysis.Normed.Ring.Finite

namespace CayleyGRHStrong

open CayleyGRHClosure

/-- The already-verified actual two-point completed-L Cayley observable is
therefore total on the full critical parameter domain exactly when the literal
textbook all-character GRH holds. -/
theorem GENERALIZED_COMPLETED_PAIR_ACTUAL_CAYLEY_OBSERVABLE_CRITICAL_TOTAL_IFF_TEXTBOOK_GRH :
    GeneralizedCompletedPairActualCayleyObservableCriticalTotal ↔
      TextbookGeneralizedRiemannHypothesis := by
  exact GENERALIZED_COMPLETED_PAIR_ACTUAL_CAYLEY_OBSERVABLE_CRITICAL_TOTAL_IFF_GRH.trans
    TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IFF_GRH.symm

/-- Closed A-tier atlas whose headline GRH statement has no primitive-character
hypothesis in its definition. -/
theorem TEXTBOOK_ALL_CHARACTERS_GRH_A_TIER_ATLAS :
    (TextbookGeneralizedRiemannHypothesis ↔ GeneralizedRiemannHypothesis) ∧
    (GeneralizedCompletedPairSlitThetaCriticalZeroFree ↔
      TextbookGeneralizedRiemannHypothesis) ∧
    (GeneralizedCompletedPairSlitThetaCriticalLogDerivativeTotal ↔
      TextbookGeneralizedRiemannHypothesis) ∧
    (GeneralizedCompletedPairActualCayleyObservableCriticalTotal ↔
      TextbookGeneralizedRiemannHypothesis) ∧
    (TextbookGeneralizedRiemannHypothesis → _root_.RiemannHypothesis) := by
  refine ⟨TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IFF_GRH, ?_, ?_, ?_, ?_⟩
  · exact GENERALIZED_COMPLETED_PAIR_SLIT_THETA_CRITICAL_ZERO_FREE_IFF_GRH.trans
      TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IFF_GRH.symm
  · exact GENERALIZED_COMPLETED_PAIR_SLIT_THETA_CRITICAL_LOG_DERIVATIVE_TOTAL_IFF_GRH.trans
      TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IFF_GRH.symm
  · exact GENERALIZED_COMPLETED_PAIR_ACTUAL_CAYLEY_OBSERVABLE_CRITICAL_TOTAL_IFF_TEXTBOOK_GRH
  · intro hText
    exact CayleyGRHClosure.GRH_IMPLIES_MATHLIB_RH
      (TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IMPLIES_GRH hText)

end CayleyGRHStrong
