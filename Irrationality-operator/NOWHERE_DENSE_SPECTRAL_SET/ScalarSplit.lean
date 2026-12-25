import NOWHERE_DENSE_SPECTRAL_SET.RemoteEndpoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Lebesgue scalar splitting by a nonatomic coordinate section.
This is the foundation of the C10 scalar purification route; there is
no vector-measure convexity or spectrality assumption here. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

def coordinateCut {d : ℕ} (i : Fin d) (t : ℝ) : Set (Fin d → ℝ) :=
  {x | x i ≤ t}

theorem NDS_coordinateCut_measurable {d : ℕ} (i : Fin d) (t : ℝ) :
    MeasurableSet (coordinateCut i t) :=
  (measurable_pi_apply i) measurableSet_Iic

/-- Coordinate hyperplanes have zero product Lebesgue volume. -/
theorem NDS_coordinate_level_null {d : ℕ} (i : Fin d) (t : ℝ) :
    volume {x : Fin d → ℝ | x i = t} = 0 := by
  classical
  let s : Fin d → Set ℝ := fun j => if j = i then {t} else univ
  have he : {x : Fin d → ℝ | x i = t} = pi univ s := by
    ext x
    constructor
    · intro hx
      refine mem_pi.mpr ?_
      intro j _
      by_cases hj : j = i
      · subst j
        simpa [s] using hx
      · simp [s,hj]
    · intro hx
      have hh := mem_pi.mp hx i (by simp)
      simpa [s] using hh
  rw [he, volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [s, Real.volume_singleton]

/-- Every finite restricted Lebesgue coordinate distribution is continuous. -/
theorem NDS_scalarSlice_continuous {d : ℕ} (E : Set (Fin d → ℝ))
    (hf : volume E ≠ ⊤) (i : Fin d) :
    Continuous (fun t : ℝ => volume.real (E ∩ coordinateCut i t)) := by
  let μ : Measure (Fin d → ℝ) := volume.restrict E
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hf.lt_top⟩
  let f (t : ℝ) : (Fin d → ℝ) → ℝ :=
    (coordinateCut i t).indicator (fun _ => 1)
  have he (t : ℝ) : (∫ x, f t x ∂μ) =
      volume.real (E ∩ coordinateCut i t) := by
    rw [show f t = (coordinateCut i t).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator_const 1 (NDS_coordinateCut_measurable i t)]
    simp only [smul_eq_mul, mul_one, μ,
      measureReal_restrict_apply (NDS_coordinateCut_measurable i t), inter_comm]
  simp_rw [← he]
  apply continuous_iff_continuousAt.2
  intro t
  have hlevel : MeasurableSet {x : Fin d → ℝ | x i = t} := by
    change MeasurableSet ((fun x : Fin d → ℝ => x i) ⁻¹' ({t} : Set ℝ))
    exact (measurable_pi_apply i) (measurableSet_singleton t)
  have hz : μ {x : Fin d → ℝ | x i = t} = 0 := by
    rw [show μ = volume.restrict E from rfl, Measure.restrict_apply hlevel]
    exact measure_mono_null inter_subset_left (NDS_coordinate_level_null i t)
  have hae : ∀ᵐ x ∂μ, x i ≠ t := by
    rw [ae_iff]
    simpa only [not_not] using hz
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    ?_ ?_ (integrable_const 1) ?_
  · exact Eventually.of_forall (fun u =>
      aestronglyMeasurable_const.indicator (NDS_coordinateCut_measurable i u))
  · exact Eventually.of_forall (fun u => Eventually.of_forall (fun x => by
      by_cases hx : x ∈ coordinateCut i u <;> simp [f,hx]))
  · filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_nhds hlt] with u hu
      simp [f, coordinateCut, hlt.le,hu.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_nhds hgt] with u hu
      simp [f, coordinateCut,not_le_of_gt hgt,not_le_of_gt hu]

/-- Exact scalar split of any bounded measurable set, by a coordinate
sublevel set. The mass requested is a real number in the full interval. -/
theorem NDS_scalarSplit {d : ℕ} (E : Set (Fin d → ℝ))
    (hm : MeasurableSet E) (hf : volume E ≠ ⊤)
    (hb : Bornology.IsBounded E) (i : Fin d) (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a ≤ volume.real E) :
    ∃ B : Set (Fin d → ℝ), MeasurableSet B ∧ B ⊆ E ∧ volume.real B = a := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  have hb' (x : Fin d → ℝ) (hx : x ∈ E) : |x i| ≤ max R 0 := by
    have hh : ‖x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
    exact (by simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm x i).trans hh : |x i| ≤ R).trans (le_max_left R 0)
  let r := max R 0
  have hlo : E ∩ coordinateCut i (-r-1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hcut⟩
    have hx' := (abs_le.mp (hb' x hx)).1
    change x i ≤ -r-1 at hcut
    change -r ≤ x i at hx'
    linarith
  have hhi : E ∩ coordinateCut i r = E := by
    refine subset_antisymm inter_subset_left ?_
    intro x hx
    exact ⟨hx,(abs_le.mp (hb' x hx)).2⟩
  have ht : a ∈ Icc (volume.real (E ∩ coordinateCut i (-r-1)))
      (volume.real (E ∩ coordinateCut i r)) := by
    rw [hlo,hhi,measureReal_empty]
    exact ⟨ha0,ha⟩
  have hr : -r-1 ≤ r := by
    have : 0 ≤ r := le_max_right R 0
    linarith
  obtain ⟨t,_,ht'⟩ := intermediate_value_Icc hr
    (NDS_scalarSlice_continuous E hf i).continuousOn ht
  exact ⟨E ∩ coordinateCut i t, hm.inter (NDS_coordinateCut_measurable i t),
    inter_subset_left,ht'⟩

#print axioms NDS_coordinate_level_null
#print axioms NDS_scalarSlice_continuous
#print axioms NDS_scalarSplit

end NowhereDenseSpectralNative
