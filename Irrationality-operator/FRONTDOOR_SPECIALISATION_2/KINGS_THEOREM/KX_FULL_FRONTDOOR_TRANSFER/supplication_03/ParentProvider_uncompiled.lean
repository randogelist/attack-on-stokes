import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.«main-endpoints».Endpoint
import Frontdoor.ProjectAssembly

/-! KX07 source candidate. Native work evidence is required separately. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- The full parent FRONTDOOR theorem, supplied by the existing project
endpoint. No new explicit mathematical hypotheses are introduced. -/
theorem kx07_parent_native : KX07Parent := by
  intro b hb
  exact NumberTheory.Frontdoor.frontdoor_native b hb

end NumberTheory.FrontdoorSpecialisation2.Kings
