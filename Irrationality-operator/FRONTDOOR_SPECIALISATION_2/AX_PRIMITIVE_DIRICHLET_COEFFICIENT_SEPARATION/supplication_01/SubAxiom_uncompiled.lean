import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».Endpoint_uncompiled

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- AX02.01: the three concrete coefficient laws. -/
structure AX02_SUB01_COEFFICIENT_LAWS : Prop where
  zero : ∀ i, dirichletCoefficient i 0 = 0
  one : ∀ i, dirichletCoefficient i 1 = 1
  mul : ∀ i m n, dirichletCoefficient i (m * n) =
    dirichletCoefficient i m * dirichletCoefficient i n

end NumberTheory.FrontdoorSpecialisation2
