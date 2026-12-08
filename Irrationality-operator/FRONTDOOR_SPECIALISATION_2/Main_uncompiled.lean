import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.Interface_uncompiled

/-!
# FRONTDOOR_SPECIALISATION_2 main conditional closure

The six mathematical AX inputs are explicit theorem arguments. The
countable-exclusion step is a proved generic bridge and is not an additional
research hypothesis.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Top-level conditional assembly from the six mathematical AX inputs.
The countable-exclusion theorem is discharged from the finite-fiber output. -/
theorem FRONTDOOR_SPECIALISATION_2_MAIN
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (AX01 : AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE)
    (AX02 : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (AX03 : AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT)
    (AX04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (AX05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (AX06 : AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  have hCoeff : LinearIndependent ℂ dirichletCoefficient :=
    AX01 ℕ DirichletLIndex ℂ dirichletCoefficient
      AX02.one AX02.mul AX02.injective
  have hLeading : DirichletShiftLeadingCoefficient :=
    AX03 hCoeff AX02.zero
  have hFibers := AX06 hLeading AX04 AX05
  intro b σ hb hs ht
  exact
    ⟨AX04.summable b σ hb hs ht,
      AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint K b σ
        (hFibers b σ hb hs ht)⟩

end NumberTheory.FrontdoorSpecialisation2
