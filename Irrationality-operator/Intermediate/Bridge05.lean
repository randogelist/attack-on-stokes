import Intermediate.Edge07
import Intermediate.Edge08

/-! B05 connects the growth-based summability and term estimate to the
actual lacunary tail bound. Native build evidence is recorded separately. -/

open Filter Topology

namespace IrrationalityOperator.Intermediate

theorem B05_lacunary_series_analytic (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    Summable (seriesTerm (lacunaryA e w) (lacunaryB b d c e)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        seriesValue (lacunaryA e w) (lacunaryB b d c e) -
          partialSum (lacunaryA e w) (lacunaryB b d c e) n ≤
            lacunaryV b d n := by
  have hs := E07_lacunary_summable b d c e w hb hd he hgrowth
  have hterm := E07_lacunary_term_envelope b d c e w hb hd he hgrowth
  exact ⟨hs, E08_lacunary_tail_envelope
    (lacunaryA e w) (lacunaryB b d c e) b d hb hd hs hterm⟩

end IrrationalityOperator.Intermediate
