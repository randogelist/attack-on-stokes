import RoyalCourtWOB.Spine.NumericRoute

/-!
Each oriented word has at most one output per input. Its graph is closed
by induction using compactness of the space of starting vertices and last
edges. The empty word accounts for connectivity by a path of length zero.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

namespace LayerRoute

open PathTest

abbrev RouteWord := List (ℕ × Bool)

/-- Keep the starting vertex and one endpoint of the last edge. -/
def project (b : Bool) (t : Vertex × Edge) : Edge := (t.1, pin b t.2)

theorem project_continuous (b : Bool) : Continuous (project b) := by
  have hx : Continuous (fun t : Vertex × Edge => t.1) := continuous_fst
  have he : Continuous (fun t : Vertex × Edge => t.2) := continuous_snd
  cases b
  · exact hx.prodMk he.fst
  · exact hx.prodMk he.snd

/-- As in PathTest.run, the head of the word is the last edge traversed. -/
def traceSet (A : ℕ → LayerCode) : RouteWord → Set Edge
  | [] => {e | e.1 = e.2}
  | d :: p => project d.2 '' {t : Vertex × Edge |
      (A d.1).edge t.2 ∧ project (!d.2) t ∈ traceSet A p}

theorem trace_closed {A : ℕ → LayerCode} (hc : ClosedLayers A) (p : RouteWord) :
    IsClosed (traceSet A p) := by
  induction p with
  | nil =>
    have hx : Continuous (fun e : Edge => e.1) := continuous_fst
    have hy : Continuous (fun e : Edge => e.2) := continuous_snd
    exact isClosed_eq hx hy
  | cons d p ih =>
    have he : Continuous (fun t : Vertex × Edge => t.2) := continuous_snd
    have ht : IsClosed {t : Vertex × Edge |
        (A d.1).edge t.2 ∧ project (!d.2) t ∈ traceSet A p} :=
      ((hc d.1).preimage he).inter (ih.preimage (project_continuous (!d.2)))
    exact (ht.isCompact.image (project_continuous d.2)).isClosed

theorem mem_cons (A : ℕ → LayerCode) (d : ℕ × Bool) (p : RouteWord) (x y : Vertex) :
    (x, y) ∈ traceSet A (d :: p) ↔
      ∃ e, (A d.1).edge e ∧ (x, pin (!d.2) e) ∈ traceSet A p ∧ pin d.2 e = y := by
  constructor
  · rintro ⟨⟨u, e⟩, ⟨he, hp⟩, h⟩
    change (u, pin d.2 e) = (x, y) at h
    have hu : u = x := congrArg Prod.fst h
    subst u
    exact ⟨e, he, hp, congrArg Prod.snd h⟩
  · rintro ⟨e, he, hp, hy⟩
    subst y
    exact ⟨(x, e), ⟨he, hp⟩, rfl⟩

theorem functional (A : ℕ → LayerCode) (p : RouteWord) :
    ∀ x y z, (x, y) ∈ traceSet A p → (x, z) ∈ traceSet A p → y = z := by
  induction p with
  | nil =>
    intro x y z hxy hxz
    change x = y at hxy
    change x = z at hxz
    exact hxy.symm.trans hxz
  | cons d p ih =>
    intro x y z hxy hxz
    obtain ⟨e, he, hpe, hey⟩ := (mem_cons A d p x y).mp hxy
    obtain ⟨f, hf, hpf, hfz⟩ := (mem_cons A d p x z).mp hxz
    have hsame := ih x _ _ hpe hpf
    have hi : Incident (pin (!d.2) e) f := by
      rw [hsame]
      exact incident_pin _ _
    have hef := (A d.1).incident_unique he hf (incident_pin (!d.2) e) hi
    subst f
    exact hey.symm.trans hfz

theorem trace_of_joined {A : ℕ → LayerCode} {x y : Vertex}
    (h : Joined (fun e => ∃ i, (A i).edge e) x y) :
    ∃ p, (x, y) ∈ traceSet A p := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | @go e he _ ih =>
    obtain ⟨i, hi⟩ := he
    obtain ⟨p, hp⟩ := ih
    exact ⟨(i, true) :: p,
      (mem_cons A (i, true) p x e.2).mpr ⟨e, hi, hp, rfl⟩⟩
  | @back e he _ ih =>
    obtain ⟨i, hi⟩ := he
    obtain ⟨p, hp⟩ := ih
    exact ⟨(i, false) :: p,
      (mem_cons A (i, false) p x e.1).mpr ⟨e, hi, hp, rfl⟩⟩

theorem joined_of_trace (A : ℕ → LayerCode) (p : RouteWord) :
    ∀ x y, (x, y) ∈ traceSet A p → Joined (fun e => ∃ i, (A i).edge e) x y := by
  induction p with
  | nil =>
    intro x y h
    change x = y at h
    subst y
    exact Joined.start
  | cons d p ih =>
    intro x y h
    obtain ⟨e, he, hp, hy⟩ := (mem_cons A d p x y).mp h
    subst y
    have ht := ih x _ hp
    have hmem : ∃ i, (A i).edge e := ⟨d.1, he⟩
    rcases d with ⟨_, b⟩
    cases b
    · exact Joined.back (e := e) hmem ht
    · exact Joined.go (e := e) hmem ht

def wordAt (n : ℕ) : RouteWord := (Encodable.decode n : Option RouteWord).getD []

theorem wordAt_encode (p : RouteWord) : wordAt (Encodable.encode p) = p :=
  congrArg (fun q : Option RouteWord => q.getD []) (Encodable.encodek p)

/-- The enumeration covers precisely the joined pairs. -/
theorem joined_iff (A : ℕ → LayerCode) (x y : Vertex) :
    Joined (fun e => ∃ i, (A i).edge e) x y ↔
      ∃ n, (x, y) ∈ traceSet A (wordAt n) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := trace_of_joined (A := A) h
    refine ⟨Encodable.encode p, ?_⟩
    rw [wordAt_encode]
    exact hp
  · rintro ⟨n, hn⟩
    exact joined_of_trace A (wordAt n) x y hn

end LayerRoute

theorem route_cover (A : ℕ → LayerCode) (hc : ClosedLayers A) :
    ∃ R : ℕ → Set Edge, (∀ n, IsClosed (R n)) ∧
      (∀ n x y z, (x, y) ∈ R n → (x, z) ∈ R n → y = z) ∧
      ∀ x y, Joined (fun e => ∃ i, (A i).edge e) x y → ∃ n, (x, y) ∈ R n :=
  ⟨fun n => LayerRoute.traceSet A (LayerRoute.wordAt n),
    fun n => LayerRoute.trace_closed hc (LayerRoute.wordAt n),
    fun n => LayerRoute.functional A (LayerRoute.wordAt n),
    fun x y => (LayerRoute.joined_iff A x y).mp⟩

end RoyalCourtWOB
