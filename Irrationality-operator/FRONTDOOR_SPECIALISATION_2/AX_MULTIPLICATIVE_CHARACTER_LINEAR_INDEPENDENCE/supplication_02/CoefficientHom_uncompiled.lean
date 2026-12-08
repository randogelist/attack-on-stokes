import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».Endpoint_uncompiled

/-! AX01: concrete adapter, conditional on AX02. Initial uncompiled source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

noncomputable def dirichletCoefficientHom
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION) :
    DirichletLIndex → ℕ →* ℂ :=
  fun i =>
    { toFun := dirichletCoefficient i
      map_one' := h.one i
      map_mul' := h.mul i }

theorem dirichletCoefficientHom_injective
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION) :
    Function.Injective (dirichletCoefficientHom h) := by
  intro i j hij
  apply h.injective
  funext n
  exact congrArg (fun f : ℕ →* ℂ => f n) hij

end NumberTheory.FrontdoorSpecialisation2
