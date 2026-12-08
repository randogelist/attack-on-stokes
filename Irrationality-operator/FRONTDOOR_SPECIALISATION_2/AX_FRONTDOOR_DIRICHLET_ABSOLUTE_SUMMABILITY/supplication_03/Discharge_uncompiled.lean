import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SubAxioms_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_03.ParentDigitSummability_uncompiled

/-! AX04.03 independent discharge target. Reuses the existing exact
digit norm identity, without the cubic or inner-comparison proofs. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_digitNorm_provided : AX04_DigitNorm := by
  intro b σ c i j
  exact ax04_term_norm_eq b σ c i j

end NumberTheory.FrontdoorSpecialisation2
