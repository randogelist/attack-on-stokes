import Ramanujanse.T3Liouville.Restart.Spine.Cost
import Ramanujanse.T3Liouville.Restart.Spine.Late
import Mathlib.Topology.MetricSpace.Cauchy

/-! R09 beyond the finite window. Energy spent after the common time
bounds every remaining payment, independently of the cutoff. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open AttackOnStokes.XRegular
open scoped Topology Interval

namespace T3Liouville.R89

/-- At a suitable finite horizon the total action is approximated to any
given accuracy, uniformly on the initial gradient ball. -/
theorem uniform_tail (ν : ℝ) (hν : 0 < ν) (R : ℝ) (hR : 0 < R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ (n : ℕ) (b : SmoothDatum), canonicalD ν hν b n 0 ≤ R →
      dist (totalAction ν hν b n) (paid ν hν b n T) ≤ ε := by
  let η := ε * (2 * ν^4) / R
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨T, hT, hlate⟩ := late_bound_of_pos ν hν R η hη
  refine ⟨T, hT, ?_⟩
  intro n b hb
  have hE : coefficientEnergy (n+1) (state ν hν b n T) ≤ R :=
    ((canonicalFamily ν hν b n).coefficientEnergy_le_initial hν.le hT.le).trans
      ((coefficientEnergy_le_dissipation _ _).trans hb)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (paid_le_total ν hν b n T hT.le))]
  apply sub_le_iff_le_add.mpr
  apply total_le_of_payments
  intro t ht
  rcases le_total t T with htT | hTt
  · exact (paid_mono ν hν b n htT hT.le).trans (le_add_of_nonneg_left hε.le)
  · apply sub_le_iff_le_add.mp
    calc
      _ ≤ η * coefficientEnergy (n+1) (state ν hν b n T) / (2 * ν ^ 4) :=
        slab_cost ν hν b n hT.le hTt hη.le (fun r hr => hlate n b hb r hr.1)
      _ ≤ η * R / (2 * ν ^ 4) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE hη.le) (by positivity)
      _ = ε := by
        dsimp only [η]
        rw [div_mul_cancel₀ _ hR.ne', mul_div_cancel_right₀ _ (by positivity : 2 * ν^4 ≠ 0)]

/-- Completeness converts approximation on one common filter into a limit.
The horizon is chosen after ε and before the varying datum and cutoff. -/
theorem limit_of_windows {ι : Type} {l : Filter ι} [l.NeBot]
    (F : ι → ℝ) (G : ℝ → ι → ℝ)
    (hfinite : ∀ T : ℝ, 0 < T → ∃ L : ℝ, Tendsto (G T) l (𝓝 L))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ᶠ i in l, dist (F i) (G T i) ≤ ε) :
    ∃ L : ℝ, Tendsto F l (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, hT, ht⟩ := htail (ε / 4) (by positivity)
  obtain ⟨L, hl⟩ := hfinite T hT
  have hhalf : ∀ᶠ i in l, dist (F i) L < ε / 2 := by
    filter_upwards [ht, Metric.tendsto_nhds.mp hl (ε / 4) (by positivity)] with i hi hi'
    exact (dist_triangle (F i) (G T i) L).trans_lt (by linarith only [hi, hi'])
  filter_upwards [hhalf.prod_mk hhalf] with p hp
  change dist (dist (F p.1) (F p.2)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have h2 := hp.2
  rw [dist_comm] at h2
  exact (dist_triangle (F p.1) L (F p.2)).trans_lt (by linarith only [hp.1, h2])

end T3Liouville.R89
end
