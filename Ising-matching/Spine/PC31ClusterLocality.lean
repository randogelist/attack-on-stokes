import Mathlib.Tactic
import Mathlib.Logic.Relation
namespace IsingMatching
def pc31RestrictedAdj {V : Type*} (S : Set V) (adj : V → V → Prop) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ adj x y
def pc31RestrictedCluster {V : Type*} (S : Set V) (adj : V → V → Prop) (o : V) : Set V :=
  {x | x ∈ S ∧ Relation.ReflTransGen (pc31RestrictedAdj S adj) o x}
theorem PC31_CLUSTER_ORIGIN {V : Type*} (S : Set V) (adj : V → V → Prop)
    (o : V) (ho : o ∈ S) : o ∈ pc31RestrictedCluster S adj o :=
  ⟨ho, Relation.ReflTransGen.refl⟩
theorem PC31_CLUSTER_SATURATION {V : Type*} (S : Set V) (adj : V → V → Prop)
    (o x y : V) (hx : x ∈ pc31RestrictedCluster S adj o)
    (hy : y ∈ S) (he : adj x y) : y ∈ pc31RestrictedCluster S adj o := by
  exact ⟨hy, hx.2.tail ⟨hx.1, hy, he⟩⟩
theorem PC31_CLUSTER_EXIT {V : Type*} (S : Set V) (adj : V → V → Prop)
    (o x y : V) (hx : x ∈ pc31RestrictedCluster S adj o)
    (hy : y ∉ pc31RestrictedCluster S adj o) (he : adj x y) : y ∉ S := by
  intro hys
  exact hy (PC31_CLUSTER_SATURATION S adj o x y hx hys he)
theorem PC31_REACHABILITY_INVARIANT {V : Type*} (K : Set V) (r : V → V → Prop)
    (hclosed : ∀ x y, x ∈ K → r x y → y ∈ K)
    {o x : V} (ho : o ∈ K) (hp : Relation.ReflTransGen r o x) : x ∈ K := by
  induction hp with
  | refl => exact ho
  | tail hab hbc ih => exact hclosed _ _ ih hbc
theorem PC31_CLUSTER_MINIMAL_LOCALITY {V : Type*} (S : Set V)
    (r s : V → V → Prop) (o : V) (ho : o ∈ S)
    (h : ∀ x y, x ∈ pc31RestrictedCluster S r o → y ∈ S → (r x y ↔ s x y)) :
    pc31RestrictedCluster S s o = pc31RestrictedCluster S r o := by
  let K := pc31RestrictedCluster S r o
  have hoK : o ∈ K := PC31_CLUSTER_ORIGIN S r o ho
  have hclosed : ∀ x y, x ∈ K → pc31RestrictedAdj S s x y → y ∈ K := by
    intro x y hx he
    exact PC31_CLUSTER_SATURATION S r o x y hx he.2.1
      ((h x y hx he.2.1).mpr he.2.2)
  apply Set.Subset.antisymm
  · intro x hx
    exact PC31_REACHABILITY_INVARIANT K (pc31RestrictedAdj S s) hclosed hoK hx.2
  · intro x hx
    refine ⟨hx.1, ?_⟩
    have hp := hx.2
    clear hx
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      have haK : _ ∈ K := ⟨hbc.1, hab⟩
      exact ih.tail ⟨hbc.1, hbc.2.1, (h _ _ haK hbc.2.1).mp hbc.2.2⟩
end IsingMatching


namespace IsingMatching
theorem PC31_CLUSTER_EVENT_LOCALITY {V : Type*}
    (S K : Set V) (r s : V → V → Prop) (o : V) (ho : o ∈ S)
    (h : ∀ x y, x ∈ K → y ∈ S → (r x y ↔ s x y)) :
    pc31RestrictedCluster S r o = K ↔ pc31RestrictedCluster S s o = K := by
  constructor
  · intro hr
    have hh := PC31_CLUSTER_MINIMAL_LOCALITY S r s o ho (by
      intro x y hx hy
      rw [hr] at hx
      exact h x y hx hy)
    exact hh.trans hr
  · intro hs
    have hh := PC31_CLUSTER_MINIMAL_LOCALITY S s r o ho (by
      intro x y hx hy
      rw [hs] at hx
      exact (h x y hx hy).symm)
    exact hh.trans hs
end IsingMatching
