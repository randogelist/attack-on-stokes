import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.«main-endpoints».Endpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.supplication_04.Subaxioms_uncompiled

/-! Conditional AX01 subspine. Every external mathematical input is an
explicit argument. The generic Dedekind endpoint remains independent of
these inputs. No AX02 provider implementation or AX03 module is required.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- The independence readout requires only the three multiplicative-family
laws; zero vanishing is not used in this theorem. -/
theorem AX01_INDEPENDENCE_OF_SUBAXIOMS
    (hOne : AX01_SUBAX_01_ONE)
    (hMul : AX01_SUBAX_02_MUL)
    (hInj : AX01_SUBAX_03_INJECTIVE) :
    LinearIndependent ℂ dirichletCoefficient := by
  let f : DirichletLIndex → ℕ →* ℂ := fun i =>
    { toFun := dirichletCoefficient i
      map_one' := hOne i
      map_mul' := hMul i }
  have hf : Function.Injective f := by
    intro i j hij
    apply hInj
    funext n
    exact congrArg (fun u : ℕ →* ℂ => u n) hij
  change LinearIndependent ℂ (fun i => (f i : ℕ → ℂ))
  exact AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE
    ℕ DirichletLIndex ℂ f hf

/-- Conditional endpoint for the whole AX01 subspine, retaining exactly
the four coefficient laws and no analytic or spectral research premises. -/
theorem AX01_SUBSPINE
    (hOne : AX01_SUBAX_01_ONE)
    (hMul : AX01_SUBAX_02_MUL)
    (hInj : AX01_SUBAX_03_INJECTIVE)
    (hZero : AX01_SUBAX_04_ZERO) :
    LinearIndependent ℂ dirichletCoefficient ∧
      (∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
        ∃ n : ℕ, 1 ≤ n ∧
          g.sum (fun i z => z * dirichletCoefficient i n) ≠ 0) := by
  have h := ax01_coefficient_separation_of_subaxioms hOne hMul hInj hZero
  exact ⟨AX01_DIRICHLET_COEFFICIENT_LINEAR_INDEPENDENCE h,
    fun g hg => AX01_POSITIVE_RELATION_WITNESS h g hg⟩

end NumberTheory.FrontdoorSpecialisation2
