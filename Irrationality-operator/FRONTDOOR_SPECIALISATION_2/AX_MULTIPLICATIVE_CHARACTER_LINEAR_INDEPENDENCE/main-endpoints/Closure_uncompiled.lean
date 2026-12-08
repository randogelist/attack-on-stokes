import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.«main-endpoints».Subspine_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».NativeProvider_uncompiled

/-! AX01 closure candidate. All four elementary sub-axioms are supplied
by AX02's native proof candidate. No explicit mathematical hypothesis
remains in AX01_CLOSURE. Native elaboration of this entire import chain
is required before declaring closure. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- AX01's exact closure target, not a conditional receiver. -/
theorem AX01_CLOSURE :
    LinearIndependent ℂ dirichletCoefficient :=
  AX01_INDEPENDENCE_OF_SUBAXIOMS
    ax02_native.one ax02_native.mul ax02_native.injective

/-- The zero coefficient for the downstream AX03 interface. -/
theorem AX01_ZERO_CLOSURE :
    ∀ i : DirichletLIndex, dirichletCoefficient i 0 = 0 :=
  ax02_native.zero

/-- The positive-index relation witness, now with no sub-axiom input. -/
theorem AX01_POSITIVE_RELATION_WITNESS_CLOSURE
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧
      g.sum (fun i z => z * dirichletCoefficient i n) ≠ 0 :=
  (AX01_SUBSPINE ax02_native.one ax02_native.mul
    ax02_native.injective ax02_native.zero).2 g hg

end NumberTheory.FrontdoorSpecialisation2
