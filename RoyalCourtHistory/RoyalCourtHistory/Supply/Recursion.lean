import RoyalCourtHistory.Supply.Reserve

/-! Simultaneous construction of all labels by transfinite recursion.
The number of earlier stages bounds the size of their union, even if
the continuum is singular. Finite tests suffice to take a limit. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Classical Cardinal

namespace Bookkeeping

variable {J : Type} {π : ℕ → ℕ} {B : Rule}

private def collect (R : J → Record) : Record where
  used := ⋃ i, (R i).used
  sel x := ⋃ i, (R i).sel x

private theorem included (R : J → Record) (i : J) : Extends (R i) (collect R) :=
  ⟨Set.subset_iUnion (fun j => (R j).used) i,
    fun x => Set.subset_iUnion (fun j => (R j).sel x) i⟩

private theorem small_collect {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ) (hi : #J ≤ κ)
    (R : J → Record) (h : ∀ i, Small κ (R i)) : Small κ (collect R) := by
  have sub : (collect R).pool ⊆ ⋃ i, (R i).pool := by
    rintro A ⟨x,hx⟩
    change A ∈ ⋃ i, (R i).sel x at hx
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i,x,hi'⟩
  exact ⟨small_family hk hi (fun i => (R i).used) (fun i => (h i).1),
    (Cardinal.mk_le_mk_of_subset sub).trans
      (small_family hk hi (fun i => (R i).pool) (fun i => (h i).2))⟩

variable [LinearOrder J]

private theorem good_collect
    (start : ∀ p : Pattern, ∃ U, Holds U B ∧ U.large (p.test π))
    (R : J → Record) (hg : ∀ i, Good π B (R i))
    (hm : ∀ i j, i < j → Extends (R i) (R j)) : Good π B (collect R) := by
  intro x p hp
  have finite_case (d : Finset J) :
      ∃ U, Holds U B ∧ U.large (p.test π) ∧
        ∀ i ∈ d, ∀ A ∈ (R i).sel x, Holds U A := by
    by_cases hd : d.Nonempty
    · let j := d.max' hd
      have ha : Away p (R j).used := fun i hi hu => hp i hi ((included R j).1 hu)
      obtain ⟨U,hU,hp'⟩ := hg j x p ha
      refine ⟨U,hU.1,hp',?_⟩
      intro i hi A hA
      have hij : i ≤ j := Finset.le_max' d i hi
      apply hU.2 A
      rcases lt_or_eq_of_le hij with h | h
      · exact (hm i j h).2 x hA
      · rwa [← h]
    · obtain ⟨U,hU,hp'⟩ := start p
      exact ⟨U,hU,hp',fun i hi => (hd ⟨i,hi⟩).elim⟩
  choose V hV using finite_case
  obtain ⟨U,hU⟩ := finLimit V
  refine ⟨U,⟨?_,?_⟩,hU _ ⟨∅,fun d _ => (hV d).2.1⟩⟩
  · intro q hq
    exact hU q ⟨∅,fun d _ => (hV d).1 q hq⟩
  · intro A hA q hq
    change A ∈ ⋃ i, (R i).sel x at hA
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hA
    exact hU q ⟨{i},fun d hd => (hV d).2.2 i (hd (Finset.mem_singleton_self i)) A hi q hq⟩

/-- The fallback is only for defining the recursion on arbitrary predecessor
values. Induction proves that each actual stage has a valid extension. -/
private def selectRecord (p : Record → Prop) : Record :=
  if h : ∃ H, p H then Classical.choose h else ⟨∅,fun _ => ∅⟩

private theorem select_spec (p : Record → Prop) (h : ∃ H, p H) : p (selectRecord p) := by
  unfold selectRecord
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem build_chain (wf : WellFounded ((· < ·) : J → J → Prop))
    (p : J → Record → Prop)
    (advance : ∀ i : J, ∀ R : Set.Iio i → Record, (∀ a : Set.Iio i, p a.val (R a)) →
      (∀ a b, a < b → Extends (R a) (R b)) →
      ∃ H, Extends (collect R) H ∧ p i H) :
    ∃ F : J → Record, (∀ i, p i (F i)) ∧ ∀ i j, i < j → Extends (F i) (F j) := by
  let nextRecord (i : J) (prev : ∀ a, a < i → Record) : Record :=
    selectRecord (fun H => Extends (collect (fun a : Set.Iio i => prev a.val a.property)) H ∧ p i H)
  let F : J → Record := wf.fix (C := fun _ => Record) nextRecord
  let ok (i : J) := (∀ a, a < i → Extends (F a) (F i)) ∧ p i (F i)
  have hall (i : J) : ok i := by
    refine wf.induction (C := ok) i ?_
    intro j ih
    let R : Set.Iio j → Record := fun a => F a.val
    have hr (a : Set.Iio j) : p a.val (R a) := (ih a.val a.property).2
    have hm (a b : Set.Iio j) (h : a < b) : Extends (R a) (R b) :=
      (ih b.val b.property).1 a.val h
    have hj : Extends (collect R) (F j) ∧ p j (F j) := by
      have he : F j = nextRecord j (fun a _ => F a) :=
        wf.fix_eq (C := fun _ => Record) nextRecord j
      rw [he]
      exact select_spec (fun H => Extends (collect R) H ∧ p j H) (advance j R hr hm)
    refine ⟨?_,hj.2⟩
    intro a ha
    have sub := included R ⟨a,ha⟩
    exact ⟨Set.Subset.trans sub.1 hj.1.1,fun x => Set.Subset.trans (sub.2 x) (hj.1.2 x)⟩
  exact ⟨F,fun i => (hall i).2,fun i j h => (hall j).1 i h⟩

private def bound (i : J) : Cardinal.{0} := max ℵ₀ #(Set.Iio i)

private theorem bound_mono {i j : J} (h : i < j) : bound i ≤ bound j := by
  have sub : Set.Iio i ⊆ Set.Iio j := by
    intro a ha
    exact lt_trans ha h
  exact max_le_max le_rfl (Cardinal.mk_le_mk_of_subset sub)

theorem run (wf : WellFounded ((· < ·) : J → J → Prop))
    (size : ∀ i : J, #(Set.Iio i) < 𝔠)
    (start : ∀ p : Pattern, ∃ U, Holds U B ∧ U.large (p.test π))
    (Goal : J → (Labels → Point) → Prop)
    (step : ∀ (i : J) (κ : Cardinal.{0}), ℵ₀ ≤ κ → κ < 𝔠 →
      ∀ H : Record, Small κ H → Good π B H → ∃ R : Record, Extends H R ∧
        Small κ R ∧ Good π B R ∧ ∀ W, Fits B R W → Goal i W) :
    ∃ W : Labels → Point, (∀ x, Holds (W x) B) ∧ ∀ i, Goal i W := by
  let p (i : J) (H : Record) := Small (bound i) H ∧ Good π B H ∧
    ∀ W, Fits B H W → Goal i W
  have advance (i : J) (R : Set.Iio i → Record) (hr : ∀ a : Set.Iio i, p a.val (R a))
      (hm : ∀ a b, a < b → Extends (R a) (R b)) :
      ∃ H, Extends (collect R) H ∧ p i H := by
    have hk : ℵ₀ ≤ bound i := le_max_left _ _
    have hi : #(Set.Iio i) ≤ bound i := le_max_right _ _
    have hc : bound i < 𝔠 := max_lt Cardinal.aleph0_lt_continuum (size i)
    have hs (a : Set.Iio i) : Small (bound i) (R a) := by
      have ha : bound a.val ≤ bound i := bound_mono a.property
      exact ⟨(hr a).1.1.trans ha,(hr a).1.2.trans ha⟩
    exact step i (bound i) hk hc (collect R) (small_collect hk hi R hs)
      (good_collect start R (fun a => (hr a).2.1) hm)
  obtain ⟨F,hF,hm⟩ := build_chain wf p advance
  obtain ⟨W,hW⟩ := good_fits (good_collect start F (fun i => (hF i).2.1) hm)
  exact ⟨W,fun x => (hW x).1,fun i => (hF i).2.2 W (hW.restrict (included F i))⟩

end Bookkeeping

/-- A simultaneous extension for every task in any set of cardinality
at most the continuum. At stage i, both reserves are charged against
max(ℵ₀, |Iio i|), independently of the size of the label set. -/
theorem simultaneous {π : ℕ → ℕ} {B : Rule}
    (start : ∀ p : Pattern, ∃ U, Holds U B ∧ U.large (p.test π))
    {D : Type} (size : Cardinal.mk D ≤ Cardinal.continuum)
    (Goal : D → (Labels → Point) → Prop)
    (step : ∀ (d : D) (κ : Cardinal.{0}), Cardinal.aleph0 ≤ κ → κ < Cardinal.continuum →
      ∀ H : Record, Small κ H → Good π B H → ∃ J : Record, Extends H J ∧
        Small κ J ∧ Good π B J ∧ ∀ W, Fits B J W → Goal d W) :
    ∃ W : Labels → Point, (∀ x, Holds (W x) B) ∧ ∀ d, Goal d W := by
  let J := (Cardinal.mk D).ord.ToType
  have he : #J = #D := Cardinal.mk_ord_toType _
  have ht : (Cardinal.mk J).ord = Ordinal.type (α := J) (· < ·) := by
    rw [he]
    exact (Ordinal.type_toType _).symm
  have small (i : J) : #(Set.Iio i) < 𝔠 :=
    lt_of_lt_of_le ((Cardinal.mk_Iio_lt i ht).trans_eq he) size
  obtain ⟨e⟩ := Cardinal.eq.mp he
  obtain ⟨W,hW,hg⟩ := Bookkeeping.run (J := J) wellFounded_lt small start
    (fun i => Goal (e i)) (fun i => step (e i))
  refine ⟨W,hW,?_⟩
  intro d
  obtain ⟨i,rfl⟩ := e.surjective d
  exact hg i

end
end RoyalCourtHistory.Supply
