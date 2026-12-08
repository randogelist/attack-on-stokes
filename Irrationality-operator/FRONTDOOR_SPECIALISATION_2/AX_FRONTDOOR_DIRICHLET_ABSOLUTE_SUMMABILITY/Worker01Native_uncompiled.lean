import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Subspine_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_03.DirichletShiftExpansion_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_03.Discharge_uncompiled

/-! Independent worker-01 support for AX04.
Reuse the analytic proof modules included in AX03's native work pass.
No import of AX04's independent cubic or inner-comparison candidates
or its public assembly. No AX03 leading-coefficient hypothesis or AX01
independence hypothesis is needed. The AX04 contract remains unchanged.
Native verification of this exact integration target is required. -/

noncomputable section

open scoped BigOperators LSeries.notation

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_worker01_cubic_from_ax03 : AX04_CubicMajorant := by
  exact ax03_cubic_hasSum

theorem ax04_worker01_inner_from_ax03 : AX04_InnerComparison := by
  intro i r n
  change ‖LSeries.term (↗(i.primitive.character))
    ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖ ≤ 1 / (n : ℝ) ^ 3
  rw [ax03_shift_term i r n]
  exact ax03_shift_term_norm_le i r n

theorem ax04_worker01_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY :=
  ax04_of_subaxioms
    ax04_worker01_cubic_from_ax03
    ax04_worker01_inner_from_ax03
    ax04_digitNorm_provided

end NumberTheory.FrontdoorSpecialisation2
