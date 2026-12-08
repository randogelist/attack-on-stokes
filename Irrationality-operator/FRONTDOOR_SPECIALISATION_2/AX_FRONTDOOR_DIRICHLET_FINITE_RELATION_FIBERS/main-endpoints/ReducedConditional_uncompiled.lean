import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Receiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.ElementaryProviders_uncompiled

/-! Optional stronger conditional AX06 endpoint. SA01 and SA03 are supplied
by independently constructed theorem bodies; SA02 remains explicit.
This does not replace ax06_of_subaxioms or change its closure criterion. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_of_late_dominance
    (K : Type*) [Field K] [Algebra K ℂ]
    (sa02 : DirichletShiftLeadingCoefficient →
      AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
      AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE → AX06_SA02_LATE_DOMINANCE) :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K := by
  intro h03 h04 h05
  exact ax06_subspine_of_late_dominance K h04.summable (sa02 h03 h04 h05)

end NumberTheory.FrontdoorSpecialisation2
