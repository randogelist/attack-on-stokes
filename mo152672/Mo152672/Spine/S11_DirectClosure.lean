import Mo152672.Spine.S09c_BufferedWeakTransport
import Mo152672.Spine.S07c_RawMollifierConvergence
import Mo152672.Spine.S10a_ConcreteDiagonal

/-! Local approximation from the exact weak datum with a single compact
buffer and a common mollifier scale for all bounded-order indices. -/
namespace OMA.S_mo_152672.Spine
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology BigOperators

variable {d : ℕ}

theorem mo_compact_indicator_integrable {K : Set (Euc d)} {p : ℝ≥0∞}
    {g : Euc d → ℝ} (hK : IsCompact K) (hp : 1 ≤ p)
    (hg : MemLp g p (volume.restrict K)) :
    MemLp (K.indicator g) p volume ∧ Integrable (K.indicator g) volume := by
  letI : IsFiniteMeasure ((volume : Measure (Euc d)).restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top
  exact ⟨(memLp_indicator_iff_restrict hK.measurableSet).mpr hg,
    (integrable_indicator_iff hK.measurableSet).mpr (hg.integrable hp)⟩

theorem MO152672_LOCAL_FROM_BUFFER
    {Ω : Set (Euc d)} {k : ℕ} {p : ℝ≥0∞}
    {u : Euc d → ℝ} {D : (Fin d → ℕ) → Euc d → ℝ}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hSob : InWkpLoc Ω k p u D) :
    LocalCompactApproximation Ω k p D := by
  classical
  intro V hV hVΩ ε hε
  obtain ⟨δ,hδ,hKc,hKΩ,hVK⟩ := mo_compact_buffer hV hΩ hVΩ
  let K := Metric.cthickening δ V
  have hD (α : Fin d → ℕ) (hα : (∑ i, α i) ≤ k) :
      MemLp (K.indicator (D α)) p volume ∧ Integrable (K.indicator (D α)) volume :=
    mo_compact_indicator_integrable hKc hp ((hSob.2 α hα).2 K hKc hKΩ)
  have hu : Integrable (K.indicator u) volume := by
    rw [← hSob.1]
    exact (hD 0 (by simp)).2
  let F (α : Fin d → ℕ) (n : ℕ) : ℝ≥0∞ :=
    eLpNorm (fun x => moBumpConv (K.indicator (D α)) n x -
      K.indicator (D α) x) p volume
  have hF (α : Fin d → ℕ) (hα : α ∈ DerivativeIndices d k) :
      Tendsto (F α) atTop (𝓝 0) := by
    have hα' : (∑ i : Fin d, α i) ≤ k :=
      (Finset.mem_filter.mp hα).2
    exact mo_bump_convolution_error_tendsto hp hpt _ (hD α hα').1
      (hD α hα').2.locallyIntegrable
  obtain ⟨N,hN⟩ := finite_common_scale (DerivativeIndices d k) F hF ε hε
  have hev := (sobolevBump_radius_tendsto (d := d)).eventually (Iio_mem_nhds hδ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hev
  let n := max N M
  have hr : (sobolevBump (d := d) n).rOut ≤ δ := (hM n (le_max_right _ _)).le
  let ρ := (sobolevBump (d := d) n).normed volume
  have hρc : HasCompactSupport ρ := (sobolevBump (d := d) n).hasCompactSupport_normed
  have hρs : ContDiff ℝ ∞ ρ := (sobolevBump (d := d) n).contDiff_normed
  refine ⟨moBumpConv (K.indicator u) n,
    smoothConvolutionRight hρc hu.locallyIntegrable hρs, ?_⟩
  intro α hα
  have hEq : ∀ x ∈ V,
      partialIter α (moBumpConv (K.indicator u) n) x - D α x =
        moBumpConv (K.indicator (D α)) n x - K.indicator (D α) x := by
    intro x hx
    have htrans := mo_buffered_weak_convolution α (hSob.2 α hα).1
      hKc hKΩ hu.locallyIntegrable hρc hρs x
      (mo_reflected_bump_buffer n hx hr)
    change partialIter α (moConv (K.indicator u) ρ) x - D α x =
      moConv (K.indicator (D α)) ρ x - K.indicator (D α) x
    rw [htrans, Set.indicator_of_mem (hVK hx)]
  calc
    _ = eLpNorm (fun x => moBumpConv (K.indicator (D α)) n x -
      K.indicator (D α) x) p (volume.restrict V) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      exact hEq x hx
    _ ≤ F α n := eLpNorm_restrict_le _ _ _ _
    _ ≤ ε := (hN n (le_max_left _ _) α (mem_derivativeIndices d k α hα)).le

#print axioms MO152672_LOCAL_FROM_BUFFER
end OMA.S_mo_152672.Spine

namespace OMA.S_mo_152672

/-- The frozen public statement, with the direct buffered construction. -/
theorem main : mainStatement := by
  intro d k Ω p hΩ hp hpt u D hSob
  exact Spine.MO152672_DIAGONAL_FROM_LOCAL hΩ
    (Spine.MO152672_LOCAL_FROM_BUFFER hΩ hp hpt hSob)

#print axioms main
end OMA.S_mo_152672
