import Intermediate.Edge05
import Intermediate.Edge06

/-! B04 connects the concrete denominator envelope to product decay.
The actual tail estimate is the sole analytic premise of this bridge.
Native build evidence is recorded separately from this source. -/
namespace IrrationalityOperator.Intermediate

theorem B04_lacunary_envelopes (A : ℕ → ℕ) (x : ℝ)
    (b d c e : ℕ) (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      x - partialSum A (lacunaryB b d c e) n ≤ lacunaryV b d n) :
    EnvelopeInputs A (lacunaryB b d c e) x
      (lacunaryU b d c e) (lacunaryV b d) := by
  exact {
    denominator_bound := E05_lacunary_denominator_envelope b d c e hb hd
    tail_bound := htail
    small_product := E06_lacunary_envelope_product_vanishes b d c e hb hd he
  }

end IrrationalityOperator.Intermediate
