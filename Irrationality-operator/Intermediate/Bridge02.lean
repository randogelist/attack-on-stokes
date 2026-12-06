import Intermediate.Edge03
import Intermediate.Edge04

/-! B02 connects the support of the actual series to its quantitative tails.
Summability and EnvelopeInputs remain explicit hypotheses.
Native build evidence is recorded separately from this source. -/
namespace IrrationalityOperator.Intermediate

theorem B02_cofinal_support_tail_admission (A B : ℕ → ℕ)
    (U V : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hs : Summable (seriesTerm A B))
    (inputs : EnvelopeInputs A B (seriesValue A B) U V)
    (hA : CofinalSupport A) : TailAdmission A B (seriesValue A B) := by
  exact E04_envelopes_to_tail_admission A B (seriesValue A B) U V inputs
    (E03_cofinal_support_positive_tail A B hB hs hA)

theorem B02_not_cofinal_exact_prefix (A B : ℕ → ℕ)
    (hA : ¬ CofinalSupport A) : ExactPrefix A B (seriesValue A B) := by
  exact E03_eventually_zero_exact_prefix A B
    (E03_not_cofinal_eventually_zero A hA)

end IrrationalityOperator.Intermediate
