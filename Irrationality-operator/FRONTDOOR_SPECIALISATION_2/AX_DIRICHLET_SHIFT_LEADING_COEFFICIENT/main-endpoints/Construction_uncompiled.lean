import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_01.LeastCoefficient_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_04.NormalizedRemainder_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_05.EventualLowerBound_uncompiled

/-! B03.8. The original interface is imported unchanged; all proof obligations are supplied by the numbered modules.
Initial construction, not natively compiled. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Initial theorem-backed provider of the exact FDSP2 AX03 bridge.
The two inputs are the original independence and zero-coordinate hypotheses;
there is no additional mathematical premise. -/
theorem AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_constructed_uncompiled :
    AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT := by
  intro hind hzero g hg
  obtain ⟨N, hN, hne, hbelow⟩ := ax03_leastCoefficient hind hzero g hg
  have hrem := ax03_normalizedRemainder g N hN hbelow
  exact ⟨N, hN, hne, hbelow, hrem, ax03_eventualLowerBound g N hN hne hrem⟩

end NumberTheory.FrontdoorSpecialisation2
