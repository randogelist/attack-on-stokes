import Intermediate.Bridge04
import Intermediate.Bridge05

/-! B06 joins the two analytic bridges: the growth hypothesis supplies
summability and every field of the concrete envelope interface.
Native build evidence is recorded separately from this source. -/

open Filter Topology

namespace IrrationalityOperator.Intermediate

theorem B06_lacunary_analytic_inputs (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    Summable (seriesTerm (lacunaryA e w) (lacunaryB b d c e)) ∧
      EnvelopeInputs (lacunaryA e w) (lacunaryB b d c e)
        (seriesValue (lacunaryA e w) (lacunaryB b d c e))
        (lacunaryU b d c e) (lacunaryV b d) := by
  obtain ⟨hs, htail⟩ := B05_lacunary_series_analytic b d c e w hb hd he hgrowth
  exact ⟨hs, B04_lacunary_envelopes (lacunaryA e w)
    (seriesValue (lacunaryA e w) (lacunaryB b d c e))
    b d c e hb hd he htail⟩

end IrrationalityOperator.Intermediate
