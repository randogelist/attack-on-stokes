import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.Interface_uncompiled

/-!
# FRONTDOOR_SPECIALISATION_2 main conditional closure

AX01 is proved from Mathlib's Dedekind linear-independence theorem.
The five remaining mathematical inputs are explicit theorem arguments.
Countable exclusion is a proved generic bridge, not a research hypothesis.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Top-level conditional assembly from the five remaining mathematical AX
inputs. AX01 is derived from AX02 and the existing Mathlib theorem. -/
theorem FRONTDOOR_SPECIALISATION_2_MAIN
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (AX02 : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (AX03 : AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT)
    (AX04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (AX05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (AX06 : AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  have hHomInj : Function.Injective (dirichletCoefficientHom AX02) :=
    dirichletCoefficientHom_injective AX02
  have hCoeff : LinearIndependent ℂ dirichletCoefficient := by
    simpa [dirichletCoefficientHom] using
      (AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE
        ℕ DirichletLIndex ℂ (dirichletCoefficientHom AX02) hHomInj)
  have hLeading : DirichletShiftLeadingCoefficient :=
    AX03 hCoeff AX02.zero
  have hFibers := AX06 hLeading AX04 AX05
  intro b σ hb hs ht
  exact
    ⟨AX04.summable b σ hb hs ht,
      AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint K b σ
        (hFibers b σ hb hs ht)⟩

end NumberTheory.FrontdoorSpecialisation2
