import RoyalCourtWOB.Spine.MatchingUnion
import RoyalCourtWOB.Spine.BatchProjection

/-! No family of choices of colorings indexed by all reals is needed.
A finite batch touches only finitely many first coordinates. -/
namespace RoyalCourtWOB

set_option autoImplicit false

def fiberKey (v : Vertex) : Vertex := (Codes.unpackEdge v).1
def fiberArg (v : Vertex) : Vertex := (Codes.unpackEdge v).2

def fiberEdge (e : Edge) : Edge := (fiberArg e.1, fiberArg e.2)

def fiberGraph (F : Vertex → Graph) : Graph :=
  fun e => fiberKey e.1 = fiberKey e.2 ∧ F (fiberKey e.1) (fiberEdge e)

theorem fiberGraph_pair (F : Vertex → Graph) (a x y : Vertex) :
    fiberGraph F (pairVertex a x, pairVertex a y) ↔ F a (x,y) := by
  simp [fiberGraph, fiberEdge, fiberKey, fiberArg, Codes.unpack_pair]

private theorem finiteColorTable (P : Vertex → (Vertex → Prop) → Prop)
    (h : ∀ a, ∃ c, P a c) (keys : List Vertex) :
    ∃ C : Vertex → Vertex → Prop, ∀ a ∈ keys, P a (C a) := by
  classical
  induction keys with
  | nil =>
    refine ⟨fun _ _ => False, ?_⟩
    intro a ha
    simp at ha
  | cons b ks ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c, hc⟩ := h b
    refine ⟨fun a => if a = b then c else C a, ?_⟩
    intro a ha
    by_cases hab : a = b
    · subst a
      simpa using hc
    · have hrest := hC a ((List.mem_cons.mp ha).resolve_left hab)
      simpa only [if_neg hab] using hrest

theorem finiteCuts_fiberGraph {F : Vertex → Graph} (h : ∀ a, FiniteCuts (F a)) :
    FiniteCuts (fiberGraph F) := by
  classical
  intro es hes
  let P : Vertex → (Vertex → Prop) → Prop :=
    fun a c => ∀ e ∈ es, fiberKey e.1 = a → Cuts c (fiberEdge e)
  have hc : ∀ a, ∃ c, P a c := by
    intro a
    let selected := es.filter (fun e => decide (fiberKey e.1 = a))
    have mem (e : Edge) : e ∈ selected ↔ e ∈ es ∧ fiberKey e.1 = a := by
      simp [selected]
    have sub : ∀ f ∈ selected.map fiberEdge, F a f := by
      intro f hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      obtain ⟨he', ha⟩ := (mem e).mp he
      rw [← ha]
      exact (hes e he').2
    obtain ⟨c, hcol⟩ := h a _ sub
    exact ⟨c, fun e he ha => hcol _ (List.mem_map.mpr ⟨e, (mem e).mpr ⟨he,ha⟩, rfl⟩)⟩
  obtain ⟨C, hC⟩ := finiteColorTable P hc (es.map (fun e => fiberKey e.1))
  refine ⟨fun v => C (fiberKey v) (fiberArg v), ?_⟩
  intro e he
  have hm : fiberKey e.1 ∈ es.map (fun f => fiberKey f.1) :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  have hcut := hC (fiberKey e.1) hm e he rfl
  change ¬ (C (fiberKey e.1) (fiberArg e.1) ↔ C (fiberKey e.2) (fiberArg e.2))
  rw [← (hes e he).1]
  exact hcut

end RoyalCourtWOB
