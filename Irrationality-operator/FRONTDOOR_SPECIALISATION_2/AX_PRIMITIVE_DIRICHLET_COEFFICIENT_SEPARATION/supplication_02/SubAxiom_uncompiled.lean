import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».Endpoint_uncompiled

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- AX02.02: equality of coefficient functions separates the odd weight. -/
def AX02_SUB02_WEIGHT_SEPARATION : Prop :=
  ∀ i j : DirichletLIndex,
    dirichletCoefficient i = dirichletCoefficient j →
    i.weight = j.weight

end NumberTheory.FrontdoorSpecialisation2
