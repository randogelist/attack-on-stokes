import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_03.SuperlacunaryGrowth_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_04.MaximalSeries_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_05.MaximalTail_uncompiled

/-! Frozen AX05 interface plus initial theorem-backed construction.
Native elaboration and proof verification have not been performed. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The maximal digit contribution, in the parent's zero-based indexing. -/
def maximalDigitTerm (b : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  (NumberTheory.Frontdoor.alphabet b σ n : ℝ) /
    (NumberTheory.Frontdoor.denom b (n + 1) : ℝ)

/-- The actual weight growth and maximal tail estimate needed by AX06. -/
structure AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE : Prop where
  domination : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    ∀ N : ℕ, 1 ≤ N →
      Filter.Tendsto
        (fun j : ℕ =>
          (N : ℝ) ^ (2 * (j + 1)) /
            (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))
        Filter.atTop (nhds (0 : ℝ))
  maximalSummable : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    Summable (maximalDigitTerm b σ)
  tail : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    ∀ j : ℕ,
      (∑' n : ℕ, maximalDigitTerm b σ (n + (j + 1))) ≤
        2 / ((NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
          (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))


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
