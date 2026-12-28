import RoyalCourtHistory.Supply.Core

/-! Small families, finite patterns and the invariant for a simultaneous construction. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Classical Cardinal

theorem idx_size : Cardinal.mk Idx = 𝔠 := Cardinal.mk_set_nat

variable {κ : Cardinal.{0}}

theorem small_join {X : Type} (hk : ℵ₀ ≤ κ) {a b : Set X}
    (ha : #a ≤ κ) (hb : #b ≤ κ) : #(a ∪ b : Set X) ≤ κ :=
  (Cardinal.mk_union_le a b).trans ((add_le_add ha hb).trans_eq (Cardinal.add_eq_self hk))

theorem small_range {X Y : Type} (f : X → Y) (h : #X ≤ κ) : #(Set.range f) ≤ κ :=
  Cardinal.mk_range_le.trans h

theorem small_one {X : Type} (hk : ℵ₀ ≤ κ) (x : X) : #({x} : Set X) ≤ κ :=
  Cardinal.mk_le_aleph0.trans hk

theorem small_family {I X : Type} (hk : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (F : I → Set X) (hf : ∀ i, #(F i) ≤ κ) : #(⋃ i, F i) ≤ κ := by
  apply (Cardinal.mk_iUnion_le F).trans
  exact (mul_le_mul' hI (ciSup_le' hf)).trans_eq (Cardinal.mul_eq_self hk)

theorem small_finsets {X : Type} (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ) : #(Finset X) ≤ κ := by
  cases finite_or_infinite X with
  | inl h =>
    letI : Finite X := h
    exact Cardinal.mk_le_aleph0.trans hk
  | inr h =>
    letI : Infinite X := h
    exact (Cardinal.mk_finset_of_infinite X).trans_le hx

theorem fresh {a : Set Idx} (ha : #a ≤ κ) (hk : κ < 𝔠) : ∃ r, r ∉ a := by
  by_contra! h
  have he : a = Set.univ := Set.eq_univ_of_forall h
  rw [he, Cardinal.mk_univ, idx_size] at ha
  exact (not_le_of_gt hk) ha

def Away (p : Pattern) (a : Set Idx) : Prop := ∀ i ∈ p.dom, i ∉ a

def emptyPat : Pattern := ⟨∅,fun _ => false,fun _ => ∅⟩

theorem emptyAway (a : Set Idx) : Away emptyPat a := by
  intro i hi
  exact (Finset.notMem_empty i hi).elim

theorem join_pattern {a : Set Idx} {p q : Pattern} (hp : Away p a) (hq : Away q a)
    (dis : ∀ r ∈ p.dom, r ∉ q.dom) (π : ℕ → ℕ) :
    ∃ t : Pattern, Away t a ∧ ∀ n, t.test π n → p.test π n ∧ q.test π n := by
  let t : Pattern := ⟨p.dom ∪ q.dom,fun i => if i ∈ p.dom then p.val i else q.val i,
    fun i => if i ∈ p.dom then p.cols i else q.cols i⟩
  refine ⟨t,?_,?_⟩
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (hp i) (hq i)
  intro n hn
  have h₁ (i : Idx) (hi : i ∈ p.dom) : i ∈ t.dom := Finset.mem_union_left _ hi
  have h₂ (i : Idx) (hi : i ∈ q.dom) : i ∈ t.dom := Finset.mem_union_right _ hi
  have h₃ (i : Idx) (hi : i ∈ q.dom) : i ∉ p.dom := fun h => dis i h hi
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i hi
    simpa only [t, if_pos hi] using hn.1 i (h₁ i hi)
  · intro i hi
    simpa only [t, if_pos hi] using hn.2 i (h₁ i hi)
  · intro i hi
    simpa only [t, if_neg (h₃ i hi)] using hn.1 i (h₂ i hi)
  · intro i hi
    simpa only [t, if_neg (h₃ i hi)] using hn.2 i (h₂ i hi)

structure Record where
  used : Set Idx
  sel : Labels → Set Rule

def Record.pool (H : Record) : Set Rule := {A | ∃ x, A ∈ H.sel x}

def Small (κ : Cardinal.{0}) (H : Record) : Prop := #H.used ≤ κ ∧ #H.pool ≤ κ

def Extends (H J : Record) : Prop :=
  H.used ⊆ J.used ∧ ∀ x, H.sel x ⊆ J.sel x

def Accept (B : Rule) (E : Set Rule) (P : Point) : Prop :=
  Holds P B ∧ ∀ A ∈ E, Holds P A

def Good (π : ℕ → ℕ) (B : Rule) (H : Record) : Prop :=
  ∀ x p, Away p H.used → ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π)

def Fits (B : Rule) (H : Record) (W : Labels → Point) : Prop :=
  ∀ x, Accept B (H.sel x) (W x)

theorem Fits.restrict {B : Rule} {H J : Record} {W : Labels → Point}
    (h : Fits B J W) (hsub : Extends H J) : Fits B H W :=
  fun x => ⟨(h x).1,fun A ha => (h x).2 A (hsub.2 x ha)⟩

theorem good_fits {π : ℕ → ℕ} {B : Rule} {H : Record} (h : Good π B H) :
    ∃ W, Fits B H W := by
  choose W hw using fun x => h x emptyPat (emptyAway _)
  exact ⟨W,fun x => (hw x).1⟩

def addRule (H : Record) (u : Set Idx) (A : Labels → Rule) : Record :=
  ⟨H.used ∪ u,fun x => insert (A x) (H.sel x)⟩

theorem add_ext (H : Record) (u : Set Idx) (A : Labels → Rule) :
    Extends H (addRule H u A) :=
  ⟨Set.subset_union_left,fun _ => Set.subset_insert _ _⟩

theorem add_small {H : Record} (hk : ℵ₀ ≤ κ) (h : Small κ H) {u : Set Idx}
    (hu : #u ≤ κ) {A : Labels → Rule} (ha : #(Set.range A) ≤ κ) :
    Small κ (addRule H u A) := by
  refine ⟨small_join hk h.1 hu,?_⟩
  apply le_trans _ (small_join hk ha h.2)
  apply Cardinal.mk_le_mk_of_subset
  rintro a ⟨x,hx⟩
  rcases Set.mem_insert_iff.mp hx with e | e
  · exact Or.inl ⟨x,e.symm⟩
  · exact Or.inr ⟨x,e⟩

theorem good_add {π : ℕ → ℕ} {B : Rule} {H : Record} {u : Set Idx} {A : Labels → Rule}
    (h : ∀ x p, Away p (H.used ∪ u) →
      ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧ Holds U (A x)) :
    Good π B (addRule H u A) := by
  intro x p hp
  obtain ⟨U,hu,hp',ha⟩ := h x p hp
  refine ⟨U,⟨hu.1,?_⟩,hp'⟩
  intro a he
  rcases Set.mem_insert_iff.mp he with rfl | k
  · exact ha
  · exact hu.2 a k

theorem Fits.added {B : Rule} {H : Record} {u : Set Idx} {A : Labels → Rule}
    {W : Labels → Point} (h : Fits B (addRule H u A) W) (x : Labels) :
    Holds (W x) (A x) := (h x).2 _ (Set.mem_insert _ _)

theorem holds_single {U : Point} {q : Test} : Holds U {q} ↔ U.large q := by
  refine ⟨fun h => h q rfl,?_⟩
  intro h r hr
  rw [Set.mem_singleton_iff.mp hr]
  exact h

end
end RoyalCourtHistory.Supply
