import RoyalCourtWOB.Spine.Ranked
import RoyalCourtWOB.Spine.Cones

/-!
Build the graph and its edge ranks from injections on the individual domains.
Only the old-component condition refers to more than one layer.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

/-- Values of send outside source do not contribute edges. -/
structure LayerCode where
  source : Set Vertex
  send : Vertex → Vertex
  inj : Set.InjOn send source
  separate : ∀ x ∈ source, ∀ y ∈ source, send x ≠ y

namespace LayerCode

def edge (C : LayerCode) (e : Edge) : Prop :=
  e.1 ∈ C.source ∧ C.send e.1 = e.2

def endpoint (C : LayerCode) (x : Vertex) : Prop :=
  ∃ e, C.edge e ∧ Incident x e

theorem distinct (C : LayerCode) {e : Edge} (he : C.edge e) : e.1 ≠ e.2 :=
  fun h => C.separate e.1 he.1 e.1 he.1 (he.2.trans h.symm)

theorem incident_unique (C : LayerCode) {e f : Edge} {x : Vertex}
    (he : C.edge e) (hf : C.edge f) (hx : Incident x e) (hy : Incident x f) :
    e = f := by
  have hfst : e.1 = f.1 := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hx.trans hy.symm
    · exact (C.separate f.1 hf.1 e.1 he.1 (hf.2.trans (hy.trans hx.symm))).elim
    · exact (C.separate e.1 he.1 f.1 hf.1 (he.2.trans (hx.trans hy.symm))).elim
    · exact C.inj he.1 hf.1 (he.2.trans (hx.trans (hy.symm.trans hf.2.symm)))
  exact Prod.ext hfst (he.2.symm.trans ((congrArg C.send hfst).trans hf.2))

/-- Read the branch coordinate without selecting an inverse of a map. -/
def branch (z : Vertex) : Vertex := fun n => z (2 * n + 1)

theorem branch_point (S : Stage) (x : Vertex) : branch (S.point x) = x := by
  funext n
  have h₀ : (2 * n + 1) % 2 ≠ 0 := by omega
  have h₁ : (2 * n + 1) / 2 = n := by omega
  simp only [branch, Stage.point, pairVertex, if_neg h₀, h₁]

/-- Realize a cone map as an oriented matching on its coded fiber. -/
def ofCone (S : Stage) (P Q : Set Vertex) (f : Vertex → Vertex)
    (hd : Disjoint P Q) (hm : Set.MapsTo f P Q) (hi : Set.InjOn f P) :
    LayerCode where
  source := S.point '' P
  send := fun z => S.point (f (branch z))
  inj := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have hxy : f x = f y := by
      have h' := congrArg branch h
      simpa only [branch_point] using h'
    exact congrArg S.point (hi hx hy hxy)
  separate := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have heq : f x = y := by
      have h' := congrArg branch h
      simpa only [branch_point] using h'
    have hq : y ∈ Q := heq ▸ hm hx
    exact Set.disjoint_left.mp hd hy hq

theorem ofCone_edge (S : Stage) (P Q : Set Vertex) (f : Vertex → Vertex)
    (hd : Disjoint P Q) (hm : Set.MapsTo f P Q) (hi : Set.InjOn f P)
    {x : Vertex} (hx : x ∈ P) :
    (ofCone S P Q f hd hm hi).edge (S.point x, S.point (f x)) := by
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  change S.point (f (branch (S.point x))) = S.point (f x)
  rw [branch_point]

end LayerCode

def earlierLayers {ι : Type u} [LinearOrder ι] (layer : ι → LayerCode)
    (i : ι) : Graph :=
  fun e => ∃ j, j < i ∧ (layer j).edge e

/-- The endpoints of a layer belong to pairwise distinct components of
the graph built strictly before that layer. -/
structure MatchingLayers (ι : Type u) [LinearOrder ι] where
  layer : ι → LayerCode
  fresh : ∀ i x y, (layer i).endpoint x → (layer i).endpoint y →
    Joined (earlierLayers layer i) x y → x = y

namespace MatchingLayers

variable {ι : Type u} [LinearOrder ι] (L : MatchingLayers ι)

def graph : Graph := fun e => ∃ i, (L.layer i).edge e

theorem not_joined_earlier {i : ι} {e : Edge} (he : (L.layer i).edge e) :
    ¬ Joined (earlierLayers L.layer i) e.1 e.2 := by
  intro hp
  exact (L.layer i).distinct he (L.fresh i e.1 e.2
    ⟨e, he, Or.inl rfl⟩ ⟨e, he, Or.inr rfl⟩ hp)

theorem uniqueLayer {i j : ι} {e : Edge} (hi : (L.layer i).edge e)
    (hj : (L.layer j).edge e) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (L.not_joined_earlier hj
      (Joined.go (e := e) ⟨i, hij, hi⟩ Joined.start)).elim
  · exact hij
  · exact (L.not_joined_earlier hi
      (Joined.go (e := e) ⟨j, hij, hj⟩ Joined.start)).elim

theorem noReverse {e : Edge} (he : L.graph e) : ¬ L.graph (e.2, e.1) := by
  obtain ⟨i, hi⟩ := he
  rintro ⟨j, hj⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact L.not_joined_earlier hj
      (Joined.back (e := e) ⟨i, hij, hi⟩ Joined.start)
  · subst j
    exact (L.layer i).separate e.1 hi.1 e.2 hj.1 hi.2
  · exact L.not_joined_earlier hi
      (Joined.back (e := (e.2, e.1)) ⟨j, hij, hj⟩ Joined.start)

/-- On an edge this is the principal lower set of its unique index.
Off the graph the cut is empty, even when the index type is empty. -/
def cut (e : Edge) : Set ι :=
  {k | ∃ i, (L.layer i).edge e ∧ k ≤ i}

def rank (e : Edge) : LowerSet ι := by
  refine ⟨L.cut e, ?_⟩
  intro a b hba ha
  obtain ⟨i, he, hai⟩ := ha
  exact ⟨i, he, le_trans hba hai⟩

theorem rank_le_iff {e f : Edge} {i j : ι}
    (he : (L.layer i).edge e) (hf : (L.layer j).edge f) :
    L.rank e ≤ L.rank f ↔ i ≤ j := by
  change (L.cut e ⊆ L.cut f) ↔ i ≤ j
  constructor
  · intro h
    have hi : i ∈ L.cut e := ⟨i, he, le_rfl⟩
    obtain ⟨k, hk, hik⟩ := h hi
    exact le_trans hik (le_of_eq (L.uniqueLayer hk hf))
  · intro hij a ha
    obtain ⟨k, hk, hak⟩ := ha
    exact ⟨j, hf, le_trans hak (le_trans (le_of_eq (L.uniqueLayer hk he)) hij)⟩

theorem rank_lt_iff {e f : Edge} {i j : ι}
    (he : (L.layer i).edge e) (hf : (L.layer j).edge f) :
    L.rank e < L.rank f ↔ i < j := by
  constructor
  · exact fun h => lt_of_not_ge (fun hji => (not_le_of_gt h) ((L.rank_le_iff hf he).mpr hji))
  · exact fun h => lt_of_not_ge (fun hfe => (not_le_of_gt h) ((L.rank_le_iff hf he).mp hfe))

theorem older_eq {i : ι} {e : Edge} (he : (L.layer i).edge e) :
    older L.graph L.rank e = earlierLayers L.layer i := by
  funext f
  apply propext
  constructor
  · rintro ⟨⟨j, hf⟩, hlt⟩
    exact ⟨j, (L.rank_lt_iff hf he).mp hlt, hf⟩
  · rintro ⟨j, hlt, hf⟩
    exact ⟨⟨j, hf⟩, (L.rank_lt_iff hf he).mpr hlt⟩

theorem ranked : RankedMatching L.graph L.rank := by
  constructor
  · rintro e ⟨i, he⟩
    exact (L.layer i).distinct he
  · rintro e f ⟨i, he⟩ ⟨j, hf⟩ heq x y hx hy hp
    have hji : j = i := le_antisymm
      ((L.rank_le_iff hf he).mp (le_of_eq heq))
      ((L.rank_le_iff he hf).mp (le_of_eq heq.symm))
    subst j
    rw [L.older_eq he] at hp
    have hxy := L.fresh i x y ⟨e, he, hx⟩ ⟨f, hf, hy⟩ hp
    subst y
    exact ⟨rfl, (L.layer i).incident_unique he hf hx hy⟩

theorem finiteCuts : FiniteCuts L.graph := finiteCuts_of_ranked L.ranked

/-- Every old tree contains two disjoint old subtrees whose cone map
is implemented on the coded source by a particular layer. -/
def Covers (S : Stage) : Prop :=
  ∀ T, S.tree T →
    ∃ (i : ι) (P Q : Set Vertex) (f : Vertex → Vertex),
      S.tree P ∧ S.tree Q ∧ P ⊆ T ∧ Q ⊆ T ∧ Disjoint P Q ∧
      S.cone P Q f ∧ ∀ y ∈ P,
        S.point y ∈ (L.layer i).source ∧
        (L.layer i).send (S.point y) = S.point (f y)

theorem matchBelow {S : Stage} (h : L.Covers S) : MatchBelow S L.graph := by
  intro T ht
  obtain ⟨i, P, Q, f, hp, hq, hpt, hqt, hd, hc, hmap⟩ := h T ht
  exact ⟨P, Q, f, hp, hq, hpt, hqt, hd, hc, fun y hy => ⟨i, hmap y hy⟩⟩

end MatchingLayers
end RoyalCourtWOB
