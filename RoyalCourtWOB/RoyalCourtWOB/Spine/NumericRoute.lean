import RoyalCourtWOB.Spine.TableLayers
import RoyalCourtWOB.Spine.Diagonal

/-!
For a fixed layer i, use the listing of its predecessors to decode
all finite routes. A test queries finitely many entries of the tables.
The quantifier bound is relative to these data, not a classification
of the set-theoretic implication or of the whole graph.
-/
namespace RoyalCourtWOB.FiniteRoute

set_option autoImplicit false

universe u

variable {ι : Type u}

/-- An abstract witness of table existence. Its use of actual edge
membership gives no algorithm for computing a projection from a tree. -/
noncomputable def projections (A : ι → LayerCode) : Tables ι := by
  classical
  exact fun i d => (Finset.univ : Finset (Pair d)).toList.filter
    (fun w => decide (∃ e, (A i).edge e ∧ record d e = w))

theorem projections_accurate (A : ι → LayerCode) : Accurate A (projections A) := by
  classical
  intro i d w
  simp [projections]

variable [LinearOrder ι]

abbrev Job := Bool × Bool × List (ℕ × Bool) × ℕ

def expand (L : InitialListings ι) (i : ι) :
    List (ℕ × Bool) → List (ι × Bool)
  | [] => []
  | (n,b) :: p =>
    match L.entry i n with
    | none => expand L i p
    | some j => (j.val, b) :: expand L i p

theorem expand_below (L : InitialListings ι) (i : ι) (p : List (ℕ × Bool)) :
    PathTest.below i (expand L i p) := by
  induction p with
  | nil => exact True.intro
  | cons z p ih =>
    rcases z with ⟨n,b⟩
    rw [expand]
    cases he : L.entry i n with
    | none => exact ih
    | some j => exact ⟨j.property, ih⟩

theorem expand_onto (L : InitialListings ι) (i : ι) (p : List (ι × Bool))
    (h : PathTest.below i p) : ∃ q, expand L i q = p := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons z p ih =>
    rcases z with ⟨j,b⟩
    obtain ⟨q,hq⟩ := ih h.2
    obtain ⟨n,hn⟩ := L.covers i j h.1
    refine ⟨(n,b) :: q, ?_⟩
    simp only [expand, hn, hq]

def widthOK (L : InitialListings ι) (tab : Tables ι) (i : ι) (m d : ℕ) : Bool :=
  match (Encodable.decode m : Option Job) with
  | none => true
  | some (a,b,p,k) =>
    if h : k < d then !(conflict tab i a b (expand L i p) d ⟨k,h⟩) else false

theorem widthOK_job (L : InitialListings ι) (tab : Tables ι) (i : ι)
    (a b : Bool) (p : List (ℕ × Bool)) (k d : ℕ) :
    widthOK L tab i (Encodable.encode (a,b,p,k)) d = true ↔
      ∃ hk : k < d, conflict tab i a b (expand L i p) d ⟨k,hk⟩ = false := by
  unfold widthOK
  rw [Encodable.encodek]
  by_cases hk : k < d
  · constructor
    · intro he
      exact ⟨hk, by simpa [hk] using he⟩
    · rintro ⟨_, he⟩
      simp [hk, he]
  · constructor
    · intro he
      simp [hk] at he
    · rintro ⟨h, _⟩
      exact (hk h).elim

/-- At each fixed layer, a universal job number and an existential
width suffice. The outer quantifier over the layer order is separate. -/
theorem numeric_iff (L : InitialListings ι) (tab : Tables ι) :
    Excludes tab ↔ ∀ i, ∀ m : ℕ, ∃ d : ℕ, widthOK L tab i m d = true := by
  constructor
  · intro h i m
    cases hm : (Encodable.decode m : Option Job) with
    | none => exact ⟨0, by simp [widthOK, hm]⟩
    | some job =>
      rcases job with ⟨a,b,p,k⟩
      obtain ⟨d,hk,hd⟩ := h i a b (expand L i p) (expand_below L i p) k
      exact ⟨d, by simp [widthOK, hm, hk, hd]⟩
  · intro h i a b p hp k
    obtain ⟨q, hq⟩ := expand_onto L i p hp
    obtain ⟨d, hd⟩ := h i (Encodable.encode (a,b,q,k))
    obtain ⟨hk, hc⟩ := (widthOK_job L tab i a b q k d).mp hd
    rw [hq] at hc
    exact ⟨d,hk,hc⟩

theorem numeric_iff_fresh {A : ι → LayerCode} {tab : Tables ι}
    (L : InitialListings ι) (ht : Accurate A tab) (hc : ClosedLayers A) :
    (∀ i, ∀ m : ℕ, ∃ d : ℕ, widthOK L tab i m d = true) ↔ LayerFresh A :=
  (numeric_iff L tab).symm.trans (excludes_iff_fresh ht hc)

theorem closed_iff_tables (L : InitialListings ι) (A : ι → LayerCode)
    (hc : ClosedLayers A) :
    LayerFresh A ↔ ∃ tab : Tables ι, CoversEdges A tab ∧
      ∀ i, ∀ m : ℕ, ∃ d : ℕ, widthOK L tab i m d = true := by
  constructor
  · intro h
    have ht := projections_accurate A
    exact ⟨projections A, ht.covers, (numeric_iff_fresh L ht hc).mpr h⟩
  · rintro ⟨tab, ht, h⟩
    exact fresh_of_cover ht ((numeric_iff L tab).mpr h)

end RoyalCourtWOB.FiniteRoute

namespace RoyalCourtWOB

set_option autoImplicit false

universe u

variable {ι : Type u} [LinearOrder ι]

def NumericLayers (F : Vertex → Graph) (active : Charts → Prop)
    (L : InitialListings ι) : Prop :=
  ∀ a, ∃ (A : ι → LayerCode) (tab : FiniteRoute.Tables ι),
    FiniteRoute.CoversEdges A tab ∧
    (∀ i, ∀ m : ℕ, ∃ d : ℕ, FiniteRoute.widthOK L tab i m d = true) ∧
    (∀ e, F a e ↔ ∃ i, (A i).edge e) ∧
    ∀ D, active D → D.code = a → ∀ T, D.tree T →
      ∃ (i : ι) (P Q : Set Vertex) (f : Vertex → Vertex),
        D.tree P ∧ D.tree Q ∧ P ⊆ T ∧ Q ⊆ T ∧ Disjoint P Q ∧
        D.cone P Q f ∧ ∀ y ∈ P, (A i).edge (y, f y)

theorem numericLayers_iff (F : Vertex → Graph) (active : Charts → Prop)
    (L : InitialListings ι) : NumericLayers F active L ↔ TableLayers F active ι := by
  constructor
  · intro h a
    obtain ⟨A, tab, ht, hn, rest⟩ := h a
    exact ⟨A, tab, ht, (FiniteRoute.numeric_iff L tab).mpr hn, rest⟩
  · intro h a
    obtain ⟨A, tab, ht, he, rest⟩ := h a
    exact ⟨A, tab, ht, (FiniteRoute.numeric_iff L tab).mp he, rest⟩

end RoyalCourtWOB
