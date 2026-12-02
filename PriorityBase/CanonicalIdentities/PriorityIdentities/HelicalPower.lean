import MethbokeAddon.FDSNR3.SchwartzPhase

open Set MeasureTheory SingularClosure
open scoped BigOperators ContDiff FourierTransform SchwartzMap ComplexConjugate

namespace MethbokeAddon.FDSNR3

example
    (β : ℝ → ℝ) (ψ : Vec → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ho : ∀ ξ : Vec, ψ (-ξ) = -ψ ξ)
    (lam t : ℝ) (f : 𝓢(Vec, Vec)) (ξ : Vec) (σ : Fin 2) :
    helicalPower σ (phaseSlice β ψ hψ hc lam t f) ξ = helicalPower σ f ξ :=
  phaseSlice_helicalPower β ψ hψ hc ho lam t f ξ σ

end MethbokeAddon.FDSNR3

#print axioms MethbokeAddon.FDSNR3.phaseSlice_helicalPower
