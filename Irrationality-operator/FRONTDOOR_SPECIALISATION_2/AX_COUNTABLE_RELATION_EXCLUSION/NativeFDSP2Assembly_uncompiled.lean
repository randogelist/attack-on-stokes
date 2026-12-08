import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.SUB_PACKAGE_CLOSURE
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».NativeProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.NativeMain_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.NativeMain_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.FDSP2Receiver_uncompiled

/-! Isolated unconditional FDSP2 assembly candidate through the native AX07
receiver. The upstream proof providers retain their own source/evidence
boundaries. This module does not replace the shared conditional capstone
or modify any upstream package. Prepared source pending a native work check. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Assembly of the exact FDSP2 target through its named native provider
candidates, with no explicit research-AX hypothesis. -/
theorem FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_native_via_AX07
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  have hLeading : DirichletShiftLeadingCoefficient :=
    AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_native
      AX01_CLOSURE AX01_ZERO_CLOSURE
  exact
    FRONTDOOR_SPECIALISATION_2_of_summable_and_finite_fibers
      K ax04_native.summable
      (ax06_native_from_isolated_providers K
        hLeading ax04_native ax05_native)

end NumberTheory.FrontdoorSpecialisation2
