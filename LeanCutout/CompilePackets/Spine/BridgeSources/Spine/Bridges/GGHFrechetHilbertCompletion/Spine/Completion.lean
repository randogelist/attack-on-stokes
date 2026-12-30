import Spine.Bridges.O4PeriodicPhysicalReference
import Spine.Bridges.DimensionalGGHMMSM
import Spine.Bridges.SobolevChart
import Mathlib.Topology.Sequences

/-!
GGH nonlinear solution image and finite-action interface.
Source baseline randogelist/attack-on-stokes at
246147b84a9a58534f4f291ebf536726ba439bbe, Spine.Bridges import environment.

Prepared source. The metric in the closure and completeness statements
is the ambient graph metric. Intrinsic length, compactness and the new
whole-space normalization are analytical results in the companion text.
-/

namespace AttackOnStokes.Bridges.GGHFrechetHilbertCompletion

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 3200000

section NonlinearImage

open SobolevChart

variable {A F X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Level A F X)

/-- Exact readout for the selected solution. -/
theorem trace_section {a : A} (ha : a ∈ p.admitted) :
    p.trace (p.sectionMap a) = a :=
  (PhysicalGraph.exactHit p.S p.B (u := p.sectionMap a) (a := a) (p.hit ha)).1

/-- Eliminate the existential datum using the original trace. -/
theorem solution_image :
    p.sectionMap '' p.admitted =
      {u : X | p.graph u = p.heat (p.trace u)} := by
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    change p.graph (p.sectionMap a) = p.heat (p.trace (p.sectionMap a))
    rw [trace_section p ha, p.hit ha]
  · intro hu
    change p.graph u = p.heat (p.trace u) at hu
    have ha : p.trace u ∈ p.admitted := ⟨u, hu⟩
    exact ⟨p.trace u, ha, p.injective ((p.hit ha).trans hu.symm)⟩

theorem closed_solution_image : IsClosed (p.sectionMap '' p.admitted) := by
  rw [solution_image p]
  have hg : Continuous p.graph :=
    continuous_iff_continuousAt.mpr fun u => (p.derivGraph u).continuousAt
  exact isClosed_eq hg (p.heat.continuous.comp p.trace.continuous)

/-- Smooth or otherwise dense initial directions approximate actual
solutions in the full ambient graph, with no density premise on admission. -/
theorem completion (core : Set A) (hd : Dense core) :
    closure (p.sectionMap '' (p.admitted ∩ core)) = p.sectionMap '' p.admitted ∧
    IsComplete (p.sectionMap '' p.admitted) := by
  have hc := closed_solution_image p
  refine ⟨le_antisymm (closure_minimal (image_mono inter_subset_left) hc) ?_,
    hc.isComplete⟩
  rintro _ ⟨a, ha, rfl⟩
  have hcl : a ∈ closure (p.admitted ∩ core) :=
    p.openAdmitted.inter_closure ⟨ha, hd a⟩
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hcont : ContinuousAt p.sectionMap a :=
    (p.localSection ha).2.2.continuousAt
  exact mem_closure_iff_seq_limit.mpr
    ⟨p.sectionMap ∘ b, fun n => ⟨b n, hb n, rfl⟩, hcont.tendsto.comp hlim⟩

end NonlinearImage

section Periodic

open O4PeriodicHalfLine O4PeriodicPhysicalData O4PeriodicPhysicalReference

/-- Raw witnesses may be redundant. Keep only the readouts that belong
to the actual periodic smooth core. -/
def smoothReadouts (q : ℕ) {ν : ℝ} (hν : 0 < ν) : Set (V q) :=
  {a | smoothData q a ∧
    ∃ w : GGHRegularRepresentative (O4PeriodicGraph.product q hν)
      (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q)
      (smoothData q) (PhysicalReference q hν), w.readout = a}

theorem periodic_completion (q : ℕ) {ν : ℝ} (hν : 0 < ν) :
    closure (O4PeriodicAtlas.chart q hν '' smoothReadouts q hν) =
      O4PeriodicAtlas.chart q hν '' O4PeriodicAtlas.admitted q hν ∧
    IsComplete (O4PeriodicAtlas.chart q hν '' O4PeriodicAtlas.admitted q hν) := by
  have he : smoothReadouts q hν = O4PeriodicAtlas.admitted q hν ∩
      {a : V q | smoothData q a} := by
    ext a
    simp only [smoothReadouts, mem_setOf_eq, mem_inter_iff,
      GGH_PERIODIC_STRICT_PHYSICAL_REFERENCE_ADMISSION q hν a, and_comm]
  rw [he]
  exact completion (O4PeriodicAtlas.level q hν) _ (smoothData_dense q)

/-- Chord splitting for two solutions, even far apart in the chart. -/
theorem periodic_chord (q : ℕ) {ν : ℝ} (hν : 0 < ν)
    {a b : V q} (ha : a ∈ O4PeriodicAtlas.admitted q hν)
    (hb : b ∈ O4PeriodicAtlas.admitted q hν) :
    let Δ := O4PeriodicAtlas.chart q hν a - O4PeriodicAtlas.chart q hν b
    ‖Δ‖ ^ 2 = ‖a - b‖ ^ 2 + ‖Δ - O4PeriodicGraph.heat q (a - b)‖ ^ 2 := by
  let Δ := O4PeriodicAtlas.chart q hν a - O4PeriodicAtlas.chart q hν b
  have he : (O4PeriodicGraph.stokesData q hν).trace Δ = a - b := by
    change O4PeriodicGraph.trace q
      (O4PeriodicAtlas.chart q hν a - O4PeriodicAtlas.chart q hν b) = a - b
    rw [map_sub, O4PeriodicAtlas.chart_trace q hν ha, O4PeriodicAtlas.chart_trace q hν hb]
  have split := criticalHeat_normSq_split (O4PeriodicGraph.stokesData q hν) Δ
  rw [he] at split
  exact split

end Periodic

section Action

open DimensionalGGHMMSM WeakQFDimensional D3_QFB.EnergyPath

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
    {S H X F Z : Type*}
    [TopologicalSpace S] [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (C : NativeModel M (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))
    {mid : D3_QFB.EnergyPath.Field M → ℝ≥0∞} {ν : ℝ}

/-- The additional direction needed beside the native finite-action lift
is a bound on the actual graph observations. Its analytical proof uses
the Stokes energy estimate. No probability premise is used. -/
theorem admitted_iff_finite_action
    (N : NativeInputs M C mid ν)
    (finiteHit : ∀ a : S, ∀ u : X, GraphHit M C a u →
      action M mid ν (C.observe u) (Ici 0) < ⊤)
    (a : S) :
    a ∈ admitted M C ↔
      ∃ p : LHPath M ν (datum M C a), action M mid ν p.1 (Ici 0) < ⊤ := by
  constructor
  · intro ha
    let u := C.view (C.solution a)
    have hu : GraphHit M C a u := N.chartHit a ha
    obtain ⟨p, hp, _⟩ := N.physical a u hu
    have he : action M mid ν p.1 (Ici 0) =
        action M mid ν (C.observe u) (Ici 0) := by
      unfold action
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [hp t ht]
    exact ⟨p, he.trans_lt (finiteHit a u hu)⟩
  · rintro ⟨p, hp⟩
    exact admitted_of_action M C N a p hp

/-- Only the two finite-action lifts and uniqueness of graph hits
are used here. The paper's stronger weak–strong uniqueness is separate. -/
theorem finite_paths_agree
    (N : NativeInputs M C mid ν) (a : S)
    (p q : LHPath M ν (datum M C a))
    (hp : action M mid ν p.1 (Ici 0) < ⊤)
    (hq : action M mid ν q.1 (Ici 0) < ⊤) :
    ∀ t : ℝ, 0 ≤ t → p.1 t = q.1 t := by
  obtain ⟨u, hu, eu⟩ := N.lift a p hp
  obtain ⟨v, hv, ev⟩ := N.lift a q hq
  have he : u = v := N.unique a u v hu hv
  intro t ht
  exact (eu t ht).symm.trans ((congrArg (fun x => C.observe x t) he).trans (ev t ht))

end Action

end
end AttackOnStokes.Bridges.GGHFrechetHilbertCompletion
