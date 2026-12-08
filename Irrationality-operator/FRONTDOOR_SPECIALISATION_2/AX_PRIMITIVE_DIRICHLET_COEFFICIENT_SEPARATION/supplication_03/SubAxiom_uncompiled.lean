import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».Endpoint_uncompiled

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Exact character equality on positive natural representatives.
No denominator cancellation at zero is used. -/
def AX02_PositiveCharacterReadout (i j : DirichletLIndex) : Prop :=
  ∀ n : ℕ, 0 < n →
    i.primitive.character (n : ZMod i.primitive.modulus) =
      j.primitive.character (n : ZMod j.primitive.modulus)

/-- AX02.03: read out both characters from equal coefficients at equal weight. -/
def AX02_SUB03_CHARACTER_READOUT : Prop :=
  ∀ i j : DirichletLIndex,
    dirichletCoefficient i = dirichletCoefficient j →
    i.weight = j.weight →
    AX02_PositiveCharacterReadout i j

end NumberTheory.FrontdoorSpecialisation2
