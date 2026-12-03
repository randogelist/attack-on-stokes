import PriorityBase.HorizonAssembly
import StrongMeasuremanPhysicalHit
import XRegular.Terminal

/-! Compare the existing periodic DU03 global solution with the registered critical graph,
using its original physical velocity, pressure and trace. -/
namespace StrongMeasureman.DU03Comparison
open AttackOnStokes AttackOnStokes.Bridges SingularClosure MethbokeAddon.WeakFouriermanB
open Set MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000

abbrev native (ν : ℝ) := DU03.ofHorizons (M3_2.periodicContext ν)

theorem physical_iff {ν : ℝ} (a : Field) (U : M3_2.PhysicalPair) :
    (native ν).globalSolution a U ↔ GlobalSmoothNSE ν a (M3_2.velocityOf U) (M3_2.pressureOf U) :=
  Iff.rfl

/-- The trace image of the periodic DU03 global predicate is exactly the
ordinary regular event, for the literal initial field. -/
theorem admits_iff_regular (ν : ℝ) (a : Field) :
    (∃ U : M3_2.PhysicalPair, (native ν).globalSolution a U) ↔ XRegular.Regular3 ν a := by
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨M3_2.velocityOf U, M3_2.pressureOf U, hU⟩
  · rintro ⟨u, p, H⟩
    exact ⟨fun t => (u t, p t), H⟩

variable {ν T : ℝ} {a : Field} {U : M3_2.PhysicalPair}

/-- The critical graph solved by this already registered DU03 witness recovers
its original velocity on the entire closed window and its exact original trace. -/
theorem graph_and_velocity (hν : 0 < ν) (hT : 0 < T) (G : (native ν).globalSolution a U) :
    let H := (physical_iff a U).mp G
    let x := PhysicalData.orbitData hν H T
    x - Periodic.product hT hν x x = Periodic.heat (T:=T) hν (PhysicalData.initial a (PhysicalData.smooth_initial H)) ∧
    ∀ t ∈ Icc 0 T, ∀ (k : FourierTrace.Lattice 3) (i : Fin 3),
      FourierTrace.coefficients PhysicalChart.M (1 / 2)
        (StokesEvaluation.trace (FourierTrace.scale PhysicalChart.M) hT
          (GraphData.solve PhysicalChart.M false hT hν x) t) k i = datumFourierCoeff (U t).1 k.val i :=
  ⟨PhysicalHit.orbit_hit hT hν G, PhysicalGraph.orbit_trace hT hν G⟩

private theorem admit_center {A X : Type*} [AddCommGroup A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : X →L[ℝ] X →L[ℝ] X} (heat : A → X) {trace : X → A} {sd : A → Prop} {sr : X → Prop}
    (charts : Set (GGHReferenceChart Q trace sd sr)) (c : GGHReferenceChart Q trace sd sr)
    (hc : c ∈ charts) {a : A} (tr : trace c.reference = a)
    (hit : criticalDuhamelGraph Q c.reference = heat a) :
    ∃ w : GGHRegularRepresentative Q heat trace sd sr,
      w.chart = c ∧ w.chart ∈ charts ∧ w.correction = 0 ∧ w.readout = a := by
  have pass : StrictCriticalAdmission c.beta
      ‖c.response (heat (trace c.reference + 0) - criticalDuhamelGraph Q c.reference)‖ := by
    rw [add_zero, tr, hit, sub_self, map_zero, norm_zero]
    exact ⟨c.beta_nonneg, le_rfl, by simp [criticalResponseGauge]⟩
  exact ⟨⟨c, 0, pass⟩, rfl, hc, rfl, (add_zero _).trans tr⟩

/-- Selection is tested on the independently supplied atlas. Any chart in that
atlas whose reference is the exact DU03 orbit graph admits the initial datum,
irrespective of which right inverse the selected chart carries. -/
theorem selected_reference (hν : 0 < ν) (hT : 0 < T) (G : (native ν).globalSolution a U)
    (sd : StokesSpectrum.H PhysicalChart.M → Prop) (sr : Periodic.Window T → Prop)
    (charts : Set (GGHReferenceChart (Periodic.product hT hν) Periodic.trace sd sr))
    (c : GGHReferenceChart (Periodic.product hT hν) Periodic.trace sd sr)
    (hc : c ∈ charts) (hx : c.reference = PhysicalData.orbitData hν G T) :
    ∃ w : GGHRegularRepresentative (Periodic.product hT hν) (Periodic.heat hν) Periodic.trace sd sr,
      w.chart = c ∧ w.chart ∈ charts ∧ w.correction = 0 ∧
        w.readout = PhysicalData.initial a (PhysicalData.smooth_initial G) := by
  let d := PhysicalData.initial a (PhysicalData.smooth_initial G)
  have tr : Periodic.trace c.reference = d := (congrArg Periodic.trace hx).trans (PhysicalData.orbitData_initial hν G T)
  have hit : criticalDuhamelGraph (Periodic.product hT hν) c.reference = Periodic.heat (T := T) hν d :=
    (congrArg (criticalDuhamelGraph (Periodic.product hT hν)) hx).trans (PhysicalHit.orbit_hit hT hν G)
  exact admit_center (Periodic.heat hν) charts c hc tr hit

#print axioms admits_iff_regular
#print axioms graph_and_velocity
#print axioms selected_reference
end
end StrongMeasureman.DU03Comparison
