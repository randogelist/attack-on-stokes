import Intermediate.Bridge01
import Intermediate.Bridge02

/-! B03 joins the arithmetic and support/tail bridges.
The resulting equivalence retains summability and quantitative envelope
inputs explicitly. Native build evidence is separate from this source. -/
namespace IrrationalityOperator.Intermediate

theorem B03_series_irrational_iff_cofinal_support (A B : ℕ → ℕ)
    (U V : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hs : Summable (seriesTerm A B))
    (inputs : EnvelopeInputs A B (seriesValue A B) U V) :
    Irrational (seriesValue A B) ↔ CofinalSupport A := by
  classical
  constructor
  · intro hirr
    by_contra hA
    exact B01_exact_prefix_not_irrational A B (seriesValue A B) hB
      (B02_not_cofinal_exact_prefix A B hA) hirr
  · intro hA
    exact B01_tail_admission_irrational A B (seriesValue A B) hB
      (B02_cofinal_support_tail_admission A B U V hB hs inputs hA)

end IrrationalityOperator.Intermediate
