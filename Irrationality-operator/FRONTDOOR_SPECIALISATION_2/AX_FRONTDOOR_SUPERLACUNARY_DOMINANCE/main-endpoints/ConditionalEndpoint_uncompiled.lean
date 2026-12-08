import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.subspine.DominationBridge_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_02.InteriorWeightLower_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_04.MaximalSeries_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_05.MaximalTail_uncompiled

/-! AX05 conditional subspine root: preserve the exact receiver,
using explicit sub-axioms only for the growth route.
The separate original unconditional growth candidate is not imported. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace NumberTheory.FrontdoorSpecialisation2

/-- Full AX05 receiver from two smaller, explicitly stated growth inputs. -/
theorem ax05_of_subaxioms
    (hWeight : AX05_SUBAX_INTERIOR_WEIGHT_LOWER)
    (hDenom : AX05_SUBAX_DENOM_GEOMETRIC_BOUND) :
    AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE := by
  refine ⟨?_, ?_, ?_⟩
  · intro b σ hb hs ht N hN
    exact ax05_domination_of_subaxioms hWeight hDenom b σ hb hs ht N hN
  · intro b σ hb _hs _ht
    have hterm : maximalDigitTerm b σ =
        NumberTheory.Frontdoor.variableTerm b (NumberTheory.Frontdoor.alphabet b σ) := by
      funext n
      rfl
    rw [hterm]
    exact ax05_maximal_series_summable b hb σ
  · intro b σ hb hs ht j
    simpa only [maximalDigitTerm, NumberTheory.Frontdoor.variableTail,
      NumberTheory.Frontdoor.variableTerm] using
      ax05_maximal_tail_bound b hb σ hs ht j

/-- Discharge the first sub-axiom through the existing FRONTDOOR
eventual clipping theorem and ceiling comparison. -/
theorem ax05_subax_weight_lower_native : AX05_SUBAX_INTERIOR_WEIGHT_LOWER := by
  intro b σ hb hs ht
  exact ax05_eventual_weight_lower b hb σ hs ht

/-- Reduced conditional endpoint: only the geometric denominator estimate
remains as an explicit input. No claim that this input is verified. -/
theorem ax05_of_denom_geometric_bound
    (hDenom : AX05_SUBAX_DENOM_GEOMETRIC_BOUND) :
    AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE :=
  ax05_of_subaxioms ax05_subax_weight_lower_native hDenom

end NumberTheory.FrontdoorSpecialisation2
