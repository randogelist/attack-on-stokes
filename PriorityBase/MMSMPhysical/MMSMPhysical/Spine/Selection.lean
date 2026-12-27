import MMSMPhysical.Spine.Graph
import MMSMQuantumExclusion.Spine.Frontier

/-! MM07–10, MM30. Select exactly the graph hits on the native datum.
The path in a glued witness is identified with the maximal physical
velocity-pressure pair. No probability appears in the representation. -/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion Set
set_option autoImplicit false

namespace MMSMPhysical.Graphs

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {F : Flow i ν} (G : Graphs F)

structure Slice (n : ℕ) where
  datum : Data i
  point : (G.slab n).B.X
  equation : (G.slab n).Hit datum point

theorem slice_strict (n : ℕ) (s : G.Slice n) :
    (G.slab n).gauge s.datum s.point < 1 :=
  (G.slab n).strict s.equation

def center (n : ℕ) (a : Data i) (ha : a ∈ F.evolution.survives n) : G.Slice n :=
  let h := (G.calibration n).2 a ha
  ⟨a, Classical.choose h, (Classical.choose_spec h).1⟩

def windows : MMSM.Windows.{0,0} (Data i) where
  Witness := G.Slice
  trace := fun _ s => s.datum
  shorten := by
    intro m n hmn a ha
    obtain ⟨s, rfl⟩ := ha
    have hn := (G.m3_evidence n s.datum s.point s.equation).1
    exact ⟨G.center m s.datum (F.evolution.survives_antitone hmn hn), rfl⟩

def charts : Charts.{0,0,0} F.evolution where
  W := G.windows
  State := SpaceField i × ScalarField i
  decode := fun n s => (G.slab n).read s.point
  sound := fun n s => (G.m3_evidence n s.datum s.point s.equation).1
  center := G.center
  read_center := fun _ _ _ => rfl
  overlap := by
    intro m n x y h t hm hn
    change x.datum = y.datum at h
    exact ((G.m3_evidence m x.datum x.point x.equation).2 t hm).trans
      ((congrArg (fun a => F.state a t) h).trans
        ((G.m3_evidence n y.datum y.point y.equation).2 t hn).symm)

/-- In contrast to an abstract lifetime predicate, model.regular is the
original independent existential ModifiedNSE regularity statement. -/
def model : MMSM.Model.{0,0} (Data i) where
  Witness := G.charts.Global
  trace := fun z => z.initial
  regular := Regular i ν

theorem physical_path_of_m3 (h : G.M3) (z : G.charts.Global) (t : Time) :
    z.path t = F.state z.initial t := by
  obtain ⟨n, ht⟩ := covered t
  let s : G.Slice n := z.slab n
  have he : s.datum = z.initial := z.trace_eq n
  exact (z.matches_on n t ht).trans
    (((h n s.datum s.point s.equation).2 t ht).trans (congrArg (fun a => F.state a t) he))

theorem physical_path (z : G.charts.Global) (t : Time) :
    z.path t = F.state z.initial t :=
  G.physical_path_of_m3 G.m3_evidence z t

theorem initial_readout (z : G.charts.Global) :
    (show SpaceField i × ScalarField i from z.path ⟨0, le_rfl⟩).1 = initial i z.initial :=
  (congrArg Prod.fst (G.physical_path z ⟨0, le_rfl⟩)).trans (F.starts z.initial)

theorem path_iff_trace (x y : G.charts.Global) :
    x.path = y.path ↔ x.initial = y.initial := by
  constructor
  · intro h
    apply initial_injective i
    exact (G.initial_readout x).symm.trans
      ((congrArg (fun f : Time → SpaceField i × ScalarField i => (f ⟨0, le_rfl⟩).1) h).trans
        (G.initial_readout y))
  · exact G.charts.path_unique x y

def M1M2 : Prop :=
  ∀ a ∈ Regular i ν, ∃ z : G.charts.Global, z.initial = a ∧ ∀ t, z.path t = F.state a t

theorem represent (h : G.M3) : G.M1M2 := by
  intro a ha
  rw [F.regular_eq] at ha
  let z := G.charts.liftRegular a ha
  have he : z.initial = a := G.charts.read_lift a ha
  refine ⟨z, he, fun t => ?_⟩
  exact (G.physical_path_of_m3 h z t).trans (congrArg (fun b => F.state b t) he)

theorem sound (h : G.M3) : G.model.admitted ⊆ G.model.regular := by
  intro a ha
  change ∃ z : G.charts.Global, z.initial = a at ha
  obtain ⟨z, rfl⟩ := ha
  change z.initial ∈ Regular i ν
  rw [F.regular_eq]
  apply (F.evolution.regular_iff_windows z.initial).mpr
  intro n
  let s : G.Slice n := z.slab n
  have he : s.datum = z.initial := z.trace_eq n
  rw [← he]
  exact (h n s.datum s.point s.equation).1

def native : MMSM.NativeSpine G.model where
  m4 := G.M4
  m3 := G.M3
  m1m2 := G.M1M2
  m4Evidence := G.calibration
  readout := G.readout
  represent := G.represent
  sound := G.sound

theorem image : G.model.admitted = Regular i ν := by
  apply Set.Subset.antisymm G.native.soundness
  intro a ha
  obtain ⟨z, hz, _⟩ := G.represent G.m3_evidence a ha
  exact ⟨z, hz⟩

theorem empty_gap : G.model.regular \ G.model.admitted = ∅ := by
  change Regular i ν \ G.model.admitted = ∅
  rw [G.image, Set.sdiff_self]

theorem measurable_admitted : MeasurableSet G.model.admitted :=
  G.charts.measurable_image G.measurable_survival

/-- Only one trace map is required by the r1 native transfer. -/
def transfer : G.charts.Transfer G.model where
  physical := F.regular_eq
  encode := fun z => z
  read_encode := fun _ => rfl

end MMSMPhysical.Graphs
end
