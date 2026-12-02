import DirichletGRHArithmetic
import CayleyGRHClosure

namespace CayleyGRHStrong

open CayleyGRHClosure

/-- Cayley zero loss tested on zeros of the actual completed Dirichlet L-function. -/
def CompletedDirichletCayleyZeroLoss
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, CompletedDirichletNontrivialZero χ s →
    CayleyRHAClosure.spectralCayleyLoss s = 0

/-- The completed-L Cayley criterion is exactly completed Dirichlet RH. -/
theorem COMPLETED_DIRICHLET_CAYLEY_ZERO_LOSS_IFF_COMPLETED_RH
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    CompletedDirichletCayleyZeroLoss χ ↔
      CompletedDirichletRiemannHypothesis χ := by
  change CayleyZeroLossFor (CompletedDirichletNontrivialZero χ) ↔
    CriticalLineZeroHypothesis (CompletedDirichletNontrivialZero χ)
  exact CAYLEY_ZERO_LOSS_FOR_IFF_CRITICAL_LINE_ZERO_HYPOTHESIS
    (CompletedDirichletNontrivialZero χ)

/-- Family-level Cayley zero loss over actual completed primitive Dirichlet L-functions. -/
def GeneralizedCompletedDirichletCayleyZeroLoss : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → CompletedDirichletCayleyZeroLoss χ

/-- First strong GRH bridge: completed-L Cayley zero loss is exactly GRH. -/
theorem GENERALIZED_COMPLETED_DIRICHLET_CAYLEY_ZERO_LOSS_IFF_GRH :
    GeneralizedCompletedDirichletCayleyZeroLoss ↔ GeneralizedRiemannHypothesis := by
  constructor
  · intro h N _ χ hχ
    exact (COMPLETED_DIRICHLET_RH_IFF_DIRICHLET_RH χ).1
      ((COMPLETED_DIRICHLET_CAYLEY_ZERO_LOSS_IFF_COMPLETED_RH χ).1 (h N χ hχ))
  · intro h N _ χ hχ
    exact (COMPLETED_DIRICHLET_CAYLEY_ZERO_LOSS_IFF_COMPLETED_RH χ).2
      ((COMPLETED_DIRICHLET_RH_IFF_DIRICHLET_RH χ).2 (h N χ hχ))

end CayleyGRHStrong
