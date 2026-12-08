import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Subspine_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_02.UniformDirichletBound_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_03.ParentDigitSummability_uncompiled

/-! Discharge the three exact subspine inputs using the existing AX04
proof candidates. This module is prepared source, not a native work pass.
The conditional subspine does not import this module. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- AX04.01: the pinned cubic p-series and its shifted sum. -/
theorem ax04_cubicMajorant_native : AX04_CubicMajorant := by
  simpa only [AX04_CubicMajorant, ax04CubicMajorant] using
    ax04_cubicMajorant_hasSum

/-- AX04.02: character norms and natural-power comparison. -/
theorem ax04_innerComparison_native : AX04_InnerComparison := by
  intro i r n
  exact ax04_inner_term_le i r n

/-- AX04.03: the exact FRONTDOOR digit norm identity. -/
theorem ax04_digitNorm_native : AX04_DigitNorm := by
  intro b σ c i j
  exact ax04_term_norm_eq b σ c i j

end NumberTheory.FrontdoorSpecialisation2
