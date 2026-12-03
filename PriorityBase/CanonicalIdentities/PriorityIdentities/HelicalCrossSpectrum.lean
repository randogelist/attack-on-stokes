import PriorityIdentities.PhasePower
import MethbokeAddon.FDSNR3.SchwartzPhase

open Set SingularClosure MethbokeAddon.FDSNR3
open scoped SchwartzMap ContDiff InnerProductSpace

namespace PriorityBase.PhasePower

/-- The two-field analogue of the native 3D helical power identity. The same
phase acts on both real Schwartz velocities before the helical measurements. -/
theorem helical_crossSpectrum (β : ℝ → ℝ) (ψ : Vec → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ho : ∀ ξ, ψ (-ξ) = -ψ ξ)
    (lam t : ℝ) (u v : 𝓢(Vec, Vec)) (ξ : Vec) (σ τ : Fin 2) :
    ⟪helicalSymbol σ ξ (fourierVelocity (phaseSlice β ψ hs hc lam t u) ξ),
      helicalSymbol τ ξ (fourierVelocity (phaseSlice β ψ hs hc lam t v) ξ)⟫_ℂ =
    ⟪helicalSymbol σ ξ (fourierVelocity u ξ), helicalSymbol τ ξ (fourierVelocity v ξ)⟫_ℂ := by
  rw [fourierVelocity_phaseSlice β ψ hs hc ho, fourierVelocity_phaseSlice β ψ hs hc ho]
  exact projected_inner_smul (helicalLinearMap σ ξ) (helicalLinearMap τ ξ)
    (norm_packetPhase β ψ lam t ξ) _ _

end PriorityBase.PhasePower
