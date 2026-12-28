import RoyalCourtWOB.Spine.FiniteRoute
import RoyalCourtWOB.Spine.Orbits

/-!
The forward proof needs only an upper bound on the projections of
each layer. The cross-model application must justify this bound.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

namespace FiniteRoute

variable {ι : Type u} [LinearOrder ι]

/-- A table may contain extra entries. Every actual edge must be
represented, but there is no obligation to realize a listed pair. -/
def CoversEdges (A : ι → LayerCode) (tab : Tables ι) : Prop :=
  ∀ i d e, (A i).edge e → record d e ∈ tab i d

theorem Accurate.covers {A : ι → LayerCode} {tab : Tables ι}
    (ht : Accurate A tab) : CoversEdges A tab :=
  fun i d e he => (ht i d _).mpr ⟨e, he, rfl⟩

theorem route_of_run {A : ι → LayerCode} {tab : Tables ι} (ht : CoversEdges A tab)
    (d : ℕ) {p : List (ι × Bool)} {w : ℕ → Edge} {x y : Vertex}
    (h : PathTest.run A Eq p w x y) :
    route tab d p (trunc d x) (trunc d y) = true := by
  induction p generalizing w y with
  | nil =>
    change x = y at h
    subst y
    simp [route]
  | cons j p ih =>
    rw [route, List.any_eq_true]
    refine ⟨record d (w 0), ht j.1 d (w 0) h.1, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, side_record, side_record]
    exact ⟨congrArg (trunc d) h.2.1,
      ih (w := fun n => w (n+1)) (y := PathTest.pin (!j.2) (w 0)) h.2.2⟩

theorem fresh_of_cover {A : ι → LayerCode} {tab : Tables ι}
    (ht : CoversEdges A tab) (hex : Excludes tab) : LayerFresh A := by
  rintro i x y ⟨e, he, hx⟩ ⟨f, hf, hy⟩ hp
  obtain ⟨a, ha⟩ := PathTest.pin_of_incident hx
  obtain ⟨b, hb⟩ := PathTest.pin_of_incident hy
  subst x
  subst y
  obtain ⟨p, w, hbelow, hr⟩ := PathTest.run_of_joined hp
  funext k
  by_contra hne
  obtain ⟨d, hk, hfalse⟩ := hex i a b p hbelow k
  have htrue : conflict tab i a b p d ⟨k,hk⟩ = true := by
    rw [conflict, List.any_eq_true]
    refine ⟨record d e, ht i d e he, List.any_eq_true.mpr ⟨record d f, ht i d f hf, ?_⟩⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, side_record, side_record]
    exact ⟨hne, route_of_run ht d hr⟩
  rw [hfalse] at htrue
  cases htrue

theorem fresh_transfer {A B : ι → LayerCode} {tab : Tables ι}
    (ground : Accurate A tab) (current : Accurate B tab)
    (closed : ClosedLayers A) (fresh : LayerFresh A) : LayerFresh B :=
  fresh_of_prefixExclusion ((excludes_iff current).mp
    ((excludes_iff_fresh ground closed).mpr fresh))

/-- The order and multiplicity of the entries in a finite table do
not matter for the exclusion property. -/
theorem excludes_congr {A : ι → LayerCode} {t u : Tables ι}
    (ht : Accurate A t) (hu : Accurate A u) : Excludes t ↔ Excludes u :=
  (excludes_iff ht).trans (excludes_iff hu).symm

/-- Two constant words are separated at the single bit. The empty
route cannot go from one to the other. Repeating the earlier matching
gives a conflict along the one-edge route. -/
def sampleTable : Tables ℕ :=
  fun _ _ => [(fun _ => false, fun _ => true)]

theorem sample_excluded :
    conflict sampleTable 1 false true [] 1 ⟨0, by omega⟩ = false := by
  have hn : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro he
    have hh : false = true := congrFun he 0
    cases hh
  simp [conflict, sampleTable, route, side, hn]

theorem sample_conflict :
    conflict sampleTable 1 false true [(0,true)] 1 ⟨0, by omega⟩ = true := by
  simp [conflict, sampleTable, route, side]

end FiniteRoute

/-- The graph and map requirements mention only the layer codes. -/
def TableLayers (F : Vertex → Graph) (active : Charts → Prop)
    (ι : Type u) [LinearOrder ι] : Prop :=
  ∀ a, ∃ (A : ι → LayerCode) (tab : FiniteRoute.Tables ι),
    FiniteRoute.CoversEdges A tab ∧ FiniteRoute.Excludes tab ∧
    (∀ e, F a e ↔ ∃ i, (A i).edge e) ∧
    ∀ D, active D → D.code = a → ∀ T, D.tree T →
      ∃ (i : ι) (P Q : Set Vertex) (f : Vertex → Vertex),
        D.tree P ∧ D.tree Q ∧ P ⊆ T ∧ Q ⊆ T ∧ Disjoint P Q ∧
        D.cone P Q f ∧ ∀ y ∈ P, (A i).edge (y, f y)

theorem TableLayers.fibers {F : Vertex → Graph} {active : Charts → Prop}
    {ι : Type u} [LinearOrder ι] (h : TableLayers F active ι) :
    FiberLayers F active ι := by
  intro a
  obtain ⟨A, tab, ht, he, hg, hc⟩ := h a
  let L : MatchingLayers ι := ⟨A, FiniteRoute.fresh_of_cover ht he⟩
  refine ⟨L, ?_, ?_⟩
  · funext e
    exact propext (hg e).symm
  · intro D hd ha
    exact hc D hd ha

end RoyalCourtWOB
