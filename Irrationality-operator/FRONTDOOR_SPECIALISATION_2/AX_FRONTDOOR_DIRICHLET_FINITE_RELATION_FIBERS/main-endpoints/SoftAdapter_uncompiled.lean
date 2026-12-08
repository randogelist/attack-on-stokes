import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Receiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE_MAIN

/-! Exact public-contract adapter. Uses the shared frozen receiver rather than
importing the initial AX06 native proof candidate. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_of_subaxioms
    (K : Type*) [Field K] [Algebra K ℂ]
    (sa01 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
      AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE → AX06_SA01_SIGNED_EXPANSION)
    (sa02 : DirichletShiftLeadingCoefficient →
      AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
      AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE → AX06_SA02_LATE_DOMINANCE)
    (sa03 : AX06_SA03_OPTION_SCALAR_IDENTITY K) :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K :=
  ax06_subspine_receiver K DirichletShiftLeadingCoefficient
    AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY
    AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE sa01 sa02 sa03

end NumberTheory.FrontdoorSpecialisation2
