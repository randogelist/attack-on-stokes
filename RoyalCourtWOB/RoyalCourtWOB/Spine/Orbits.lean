import RoyalCourtWOB.Spine.Fibers
import RoyalCourtWOB.Spine.Support

/-!
Use just the orbit obtained from the designated branch by finitely many
admissible maps. The intended maps are coded homeomorphisms. Identifying
the orbit with branches giving the required tail semantics is external.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

structure Charts where
  code : Vertex
  seed : Vertex
  tree : Set Vertex → Prop
  cone : Set Vertex → Set Vertex → (Vertex → Vertex) → Prop
  intoTree : ∀ T, tree T → ∃ f, cone Set.univ T f
  bij : ∀ P Q f, cone P Q f → Set.BijOn f P Q

namespace Charts

inductive Orbit (D : Charts) : Vertex → Prop where
  | initial : Orbit D D.seed
  | step {P Q : Set Vertex} {f : Vertex → Vertex} {y : Vertex} :
      Orbit D y → y ∈ P → D.cone P Q f → Orbit D (f y)

theorem orbit_induction (D : Charts) (H : Vertex → Prop) (hi : H D.seed)
    (hs : ∀ P Q f, D.cone P Q f → ∀ y ∈ P, H y → H (f y)) :
    ∀ y, D.Orbit y → H y := by
  intro y hy
  induction hy with
  | initial => exact hi
  | step _ hm hc ih => exact hs _ _ _ hc _ hm ih

def stage (D : Charts) : Stage where
  code := D.code
  tree := D.tree
  generic := D.Orbit
  cone := D.cone

theorem transport (D : Charts) : Transport D.stage where
  seed := ⟨D.seed, Orbit.initial⟩
  intoTree := D.intoTree
  maps := fun P Q f hf _ hy => (D.bij P Q f hf).1 hy
  preserves := fun _ _ _ hf _ hy hg => Orbit.step hg hy hf

end Charts

/-- Each tree in a particular fiber has a matched subcone at some
layer of that fiber. The layer acts on the branch coordinate alone. -/
def RawCovers {ι : Type u} [LinearOrder ι] (L : MatchingLayers ι) (D : Charts) : Prop :=
  ∀ T, D.tree T →
    ∃ (i : ι) (P Q : Set Vertex) (f : Vertex → Vertex),
      D.tree P ∧ D.tree Q ∧ P ⊆ T ∧ Q ⊆ T ∧ Disjoint P Q ∧
      D.cone P Q f ∧ ∀ y ∈ P, (L.layer i).edge (y, f y)

/-- No global function choosing decompositions for all fibers. -/
def FiberLayers (F : Vertex → Graph) (active : Charts → Prop)
    (ι : Type u) [LinearOrder ι] : Prop :=
  ∀ a, ∃ L : MatchingLayers ι, L.graph = F a ∧
    ∀ D, active D → D.code = a → RawCovers L D

variable {F : Vertex → Graph} {active : Charts → Prop} {ι : Type u} [LinearOrder ι]

theorem FiberLayers.finite (h : FiberLayers F active ι) : FiniteCuts (fiberGraph F) := by
  apply finiteCuts_fiberGraph
  intro a
  obtain ⟨L, he, _⟩ := h a
  rw [← he]
  exact L.finiteCuts

theorem FiberLayers.matching (h : FiberLayers F active ι) {D : Charts} (hd : active D) :
    MatchBelow D.stage (fiberGraph F) := by
  obtain ⟨L, he, hcover⟩ := h D.code
  intro T ht
  obtain ⟨i, P, Q, f, hp, hq, hpt, hqt, hdis, hc, hm⟩ := hcover D hd rfl T ht
  refine ⟨P, Q, f, hp, hq, hpt, hqt, hdis, hc, ?_⟩
  intro y hy
  apply (fiberGraph_pair F D.code y (f y)).mpr
  rw [← he]
  exact ⟨i, hm y hy⟩

end RoyalCourtWOB
