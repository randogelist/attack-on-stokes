import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Contract_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_03.SuperlacunaryGrowth_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_04.MaximalSeries_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_05.MaximalTail_uncompiled

/-! Original unconditional AX05 candidate, retained separately from the
conditional subspine. Native elaboration remains pending. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Initial unconditional source construction of the frozen AX05 receiver.
No external research premise is added. Native elaboration remains pending. -/
theorem ax05_native : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE := by
  refine ⟨?_, ?_, ?_⟩
  · intro b σ hb hs ht N _hN
    exact ax05_shifted_weight_dominance b hb σ hs ht N
  · intro b σ hb _hs _ht
    simpa only [maximalDigitTerm, NumberTheory.Frontdoor.variableTerm] using
      ax05_maximal_series_summable b hb σ
  · intro b σ hb hs ht j
    simpa only [maximalDigitTerm, NumberTheory.Frontdoor.variableTail,
      NumberTheory.Frontdoor.variableTerm] using
      ax05_maximal_tail_bound b hb σ hs ht j

end NumberTheory.FrontdoorSpecialisation2
