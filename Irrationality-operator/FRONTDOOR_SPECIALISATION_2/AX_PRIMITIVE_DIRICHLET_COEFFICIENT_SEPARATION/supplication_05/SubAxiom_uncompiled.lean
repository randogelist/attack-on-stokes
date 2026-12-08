import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_03.SubAxiom_uncompiled

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- AX02.05: recover the dependent index from recovered weight, modulus,
and positive-integer character readout. This does not assume coefficient
injectivity as a premise. -/
def AX02_SUB05_INDEX_RECOVERY : Prop :=
  ∀ i j : DirichletLIndex,
    i.weight = j.weight →
    i.primitive.modulus = j.primitive.modulus →
    AX02_PositiveCharacterReadout i j →
    i = j

end NumberTheory.FrontdoorSpecialisation2
