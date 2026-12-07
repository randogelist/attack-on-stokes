import Spine.M07.RegularRepresentation
import Spine.Bridges.CriticalDuhamel
import Spine.Bridges.PhysicalGraph
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The smooth data that have a strict M7 chart form an open event whenever
the heat lift is continuous on the data space. A chart is held fixed as the
datum varies, and the correction is chosen to preserve the original trace. -/

namespace StrongMeasureman
open AttackOnStokes Set MeasureTheory

variable {S A X : Type*} [TopologicalSpace S] [AddCommGroup A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
  (smoothData : A → Prop) (smoothRef : X → Prop)
  (charts : Set (GGHReferenceChart Q trace smoothData smoothRef)) (datum : S → A)

/-- Readout on the original smooth datum, using only the selected reference charts. -/
def atlasTraces : Set S :=
  {s | ∃ w : GGHRegularRepresentative Q heat trace smoothData smoothRef,
    w.chart ∈ charts ∧ w.readout = datum s}

omit [TopologicalSpace S] in
theorem mem_atlasTraces_iff (s : S) :
    s ∈ atlasTraces Q heat trace smoothData smoothRef charts datum ↔
      ∃ c ∈ charts, criticalResponseGauge c.beta
        ‖c.response (heat (datum s) - criticalDuhamelGraph Q c.reference)‖ < 1 := by
  constructor
  · rintro ⟨w, hw, htrace⟩
    refine ⟨w.chart, hw, ?_⟩
    rw [← htrace]
    exact w.admitted.2.2
  · rintro ⟨c, hc, hpass⟩
    let d := datum s - trace c.reference
    have hd : trace c.reference + d = datum s := by dsimp [d]; abel
    refine ⟨⟨c, d, ?_⟩, hc, hd⟩
    rw [hd]
    exact ⟨c.beta_nonneg, norm_nonneg _, hpass⟩

theorem isOpen_atlasTraces (hheat : Continuous (fun s => heat (datum s))) :
    IsOpen (atlasTraces Q heat trace smoothData smoothRef charts datum) := by
  have heq : atlasTraces Q heat trace smoothData smoothRef charts datum =
      ⋃ c ∈ charts, {s | criticalResponseGauge c.beta
        ‖c.response (heat (datum s) - criticalDuhamelGraph Q c.reference)‖ < 1} := by
    ext s
    simp only [mem_atlasTraces_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [heq]
  refine isOpen_iUnion fun c => isOpen_iUnion fun _ => ?_
  exact isOpen_lt (continuous_const.mul
    (c.response.continuous.comp (hheat.sub continuous_const)).norm) continuous_const

theorem measurableSet_atlasTraces [MeasurableSpace S] [OpensMeasurableSpace S]
    (hheat : Continuous (fun s => heat (datum s))) :
    MeasurableSet (atlasTraces Q heat trace smoothData smoothRef charts datum) :=
  (isOpen_atlasTraces Q heat trace smoothData smoothRef charts datum hheat).measurableSet

/-- Under a full-support law, one admitted datum gives positive mass to the readout event. -/
theorem measure_atlasTraces_pos [MeasurableSpace S] (μ : Measure S) [μ.IsOpenPosMeasure]
    (hheat : Continuous (fun s => heat (datum s)))
    (hw : (atlasTraces Q heat trace smoothData smoothRef charts datum).Nonempty) :
    0 < μ (atlasTraces Q heat trace smoothData smoothRef charts datum) :=
  (isOpen_atlasTraces Q heat trace smoothData smoothRef charts datum hheat).measure_pos μ hw

/-- Use a smooth exact trajectory as its own strict reference when its
linearized graph has a bounded right inverse. -/
theorem representative_at_reference (a : A) (u : X)
    (hs : smoothRef u) (ha : smoothData a) (tr : trace u = a)
    (hit : criticalDuhamelGraph Q u = heat a) (R : X →L[ℝ] X)
    (inv : ∀ e, gghLinearized Q u (R e) = e) :
    ∃ w : GGHRegularRepresentative Q heat trace smoothData smoothRef,
      w.chart.reference = u ∧ w.correction = 0 ∧ w.readout = a := by
  let P := (ContinuousLinearMap.compL ℝ X X X R).comp Q
  let c : GGHReferenceChart Q trace smoothData smoothRef :=
    ⟨u, hs, tr ▸ ha, R, P, ‖P‖, norm_nonneg _, inv, fun _ _ => rfl, P.le_opNorm₂⟩
  have hadm : StrictCriticalAdmission c.beta
      ‖c.response (heat (trace c.reference + 0) - criticalDuhamelGraph Q c.reference)‖ := by
    change StrictCriticalAdmission ‖P‖ ‖R (heat (trace u + 0) - criticalDuhamelGraph Q u)‖
    rw [add_zero, tr, hit, sub_self, map_zero, norm_zero]
    exact ⟨norm_nonneg _, le_rfl, by simp [criticalResponseGauge]⟩
  exact ⟨⟨c, 0, hadm⟩, rfl, rfl, (add_zero _).trans tr⟩

end StrongMeasureman

namespace StrongMeasureman.Periodic
open AttackOnStokes AttackOnStokes.Bridges FourierTrace StokesSpectrum GraphData
open CriticalDuhamel
open scoped ENNReal Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000

/-- Homogeneous order 1/2 on the three-torus. -/
abbrev model := CriticalDuhamel.Periodic.model 1 true
abbrev Window (T : ℝ) := Data model T

variable {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)

def product : Window T →L[ℝ] Window T →L[ℝ] Window T :=
  M4_2.signedDuhamel (ResponseCoordinates.coordinates model hν)
    (NormalizedResponse.force model (CriticalDuhamel.Periodic.embedding 1 true hT hν)
      (by unfold CriticalDuhamel.Periodic.constant; positivity)
      (CriticalDuhamel.Periodic.convection 1 true))

abbrev heat := PhysicalGraph.heat (ResponseCoordinates.coordinates (T := T) model hν)
abbrev trace (u : Window T) : H model := u.fst

/-- An exact smooth graph hit is an admissible M7 reference. Its response is the
registered native two-sided inverse on this horizon. The correction and gauge
both vanish for the original trace, regardless of the size of the hit. -/
theorem representative_of_smooth_hit (smoothData : H model → Prop)
    (smoothRef : Window T → Prop) (a : H model) (u : Window T)
    (hs : smoothRef u) (ha : smoothData a)
    (hit : criticalDuhamelGraph (product hT hν) u = heat hν a) :
    ∃ w : GGHRegularRepresentative (product hT hν) (heat hν) trace smoothData smoothRef,
      w.chart.reference = u ∧ w.correction = 0 ∧ w.readout = a := by
  let S := ResponseCoordinates.coordinates (T := T) model hν
  let Q := product hT hν
  let ctx := CriticalDuhamel.Periodic.aggregateContext 1 true hT hν
    (ContinuousLinearEquiv.refl ℝ (Window T))
  have inverse := (CriticalDuhamel.Periodic.aggregate 1 true hT hν
    (ContinuousLinearEquiv.refl ℝ (Window T))).2.1.1
  let B := NormalizedResponse.force model (CriticalDuhamel.Periodic.embedding 1 true hT hν)
    (by unfold CriticalDuhamel.Periodic.constant; positivity)
    (CriticalDuhamel.Periodic.convection 1 true)
  exact representative_at_reference Q (heat hν) trace smoothData smoothRef a u hs ha
    (PhysicalGraph.exactHit S B hit).1 hit (ctx.inverse u) (fun e => (inverse u e).1)

end
end StrongMeasureman.Periodic
