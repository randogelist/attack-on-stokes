import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_03.SubAxiom_uncompiled

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- AX02.04: recover the primitive moduli from positive character readout.
The intended native proof uses common-level lifts and conductor invariance. -/
def AX02_SUB04_PRIMITIVE_CONDUCTOR_RECOVERY : Prop :=
  ∀ i j : DirichletLIndex,
    AX02_PositiveCharacterReadout i j →
    i.primitive.modulus = j.primitive.modulus

end NumberTheory.FrontdoorSpecialisation2
