import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.Interface_uncompiled

/-! Prepared AX interface; all research inputs are explicit propositions.
Native elaboration and proof verification have not been performed. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Top-level conditional assembly. Every AX argument is consumed by the
proof, and AX03/AX06/AX07 are implication interfaces with genuine earlier
inputs. The target is the unchanged code-level specialization theorem. -/
theorem FRONTDOOR_SPECIALISATION_2_MAIN
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (AX01 : AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE)
    (AX02 : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (AX03 : AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT)
    (AX04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (AX05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (AX06 : AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K)
    (AX07 : AX_COUNTABLE_RELATION_EXCLUSION K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  have hCoeff : LinearIndependent ℂ dirichletCoefficient :=
    AX01 ℕ DirichletLIndex ℂ dirichletCoefficient
      AX02.one AX02.mul AX02.injective
  have hLeading : DirichletShiftLeadingCoefficient :=
    AX03 hCoeff AX02.zero
  have hFibers := AX06 hLeading AX04 AX05
  intro b σ hb hs ht
  exact ⟨AX04.summable b σ hb hs ht,
    AX07 b σ (hFibers b σ hb hs ht).endpoint_finite⟩

/-- Six-input form, discharging AX07 through the existing conditional
countability bridge. This is not a research-hypothesis-free theorem. -/
theorem FRONTDOOR_SPECIALISATION_2_MAIN_of_AX01_to_AX06
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (AX01 : AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE)
    (AX02 : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (AX03 : AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT)
    (AX04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (AX05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (AX06 : AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  exact FRONTDOOR_SPECIALISATION_2_MAIN K AX01 AX02 AX03 AX04 AX05 AX06
    (AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint K)

end NumberTheory.FrontdoorSpecialisation2
