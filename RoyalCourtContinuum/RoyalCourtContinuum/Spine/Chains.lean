import RoyalCourtContinuum.Spine.Bounds

/-! The ordinal spectrum of the pullback order. We use initial segments
of the indexing ordinal itself, without assuming that the carrier cardinal
or its power set is regular. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open scoped Cardinal
universe u

namespace Spectrum

/-- All indices below a given one map into a single lower cone. -/
theorem initial_bound {α : Type u} [Infinite α] {I : Type u} [LinearOrder I]
    (e : I ↪o Court α) (i : I) : #(Set.Iio i) ≤ (2 : Cardinal.{u}) ^ #α := by
  let g : Set.Iio i → Set.Iic (e i) := fun j => ⟨e j.val, (e.strictMono j.property).le⟩
  have hg : Function.Injective g := by
    intro j k he
    have hk : e j.val = e k.val := congrArg Subtype.val he
    exact Subtype.ext (e.injective hk)
  exact (Cardinal.mk_le_of_injective hg).trans (cone_bound (e i))

/-- The first excluded ordinal would contain a point with too many predecessors. -/
theorem upper {α : Type u} [Infinite α] {o : Ordinal.{u}} (e : o.ToType ↪o Court α) :
    o ≤ (Order.succ ((2 : Cardinal.{u}) ^ #α)).ord := by
  by_contra hn
  have h : (Order.succ ((2 : Cardinal.{u}) ^ #α)).ord < Ordinal.type (α := o.ToType) (· < ·) := by
    have ht : Ordinal.type (α := o.ToType) (· < ·) = o := Ordinal.type_toType o
    rw [ht]
    exact lt_of_not_ge hn
  obtain ⟨i,hi⟩ := Ordinal.typein_surj (α := o.ToType) (· < ·) h
  have hb : (Ordinal.typein (α := o.ToType) (· < ·) i).card ≤ (2 : Cardinal.{u}) ^ #α := by
    rw [Ordinal.card_typein]
    exact initial_bound e i
  rw [hi, Cardinal.card_ord] at hb
  exact (not_le_of_gt (Order.lt_succ _)) hb

/-- Recursion includes the endpoint, since every proper initial segment
has at most 2^κ indices even at the initial ordinal of (2^κ)⁺. -/
theorem realize (α : Type u) [Infinite α] {o : Ordinal.{u}}
    (h : o ≤ (Order.succ ((2 : Cardinal.{u}) ^ #α)).ord) : Nonempty (o.ToType ↪o Court α) := by
  have small (i : o.ToType) : #(Set.Iio i) ≤ (2 : Cardinal.{u}) ^ #α := by
    have hi := Order.lt_succ_iff.mp
      (Cardinal.lt_ord.mp (lt_of_lt_of_le (Ordinal.typein_lt_self i) h))
    rw [Ordinal.card_typein] at hi
    exact hi
  have stage (i : o.ToType) (prev : ∀ j, j < i → Court α) :
      ∃ x : Court α, ∀ j (hj : j < i), prev j hj < x := by
    let g : Set.Iio i → Court α := fun j => prev j.val j.property
    have hg : #(Set.range g) ≤ (2 : Cardinal.{u}) ^ #α := Cardinal.mk_range_le.trans (small i)
    obtain ⟨x,hx⟩ := strict_upper (Set.range g) hg
    exact ⟨x, fun j hj => hx (prev j hj) ⟨⟨j,hj⟩,rfl⟩⟩
  let op (i : o.ToType) (prev : ∀ j, j < i → Court α) :=
    Classical.choose (stage i prev)
  have wf : WellFounded ((· < ·) : o.ToType → o.ToType → Prop) := wellFounded_lt
  let c : o.ToType → Court α := wf.fix (C := fun _ => Court α) op
  have hc (i : o.ToType) : ∀ j, j < i → c j < c i := by
    have he : c i = op i (fun j _ => c j) := wf.fix_eq (C := fun _ => Court α) op i
    rw [he]
    exact Classical.choose_spec (stage i (fun j _ => c j))
  have hm : StrictMono c := by
    intro i j hij
    exact hc j i hij
  exact ⟨OrderEmbedding.ofStrictMono c hm⟩

end Spectrum

/-- The exact spectrum of well-ordered chains. -/
theorem ROYAL_COURT_CHAIN_SPECTRUM (α : Type u) [Infinite α] (o : Ordinal.{u}) :
    Nonempty (o.ToType ↪o Court α) ↔ o ≤ (Order.succ ((2 : Cardinal.{u}) ^ #α)).ord := by
  constructor
  · rintro ⟨e⟩
    exact Spectrum.upper e
  · exact Spectrum.realize α

/-- Existence of a final point over a chain of type μ.ord tests μ ≤ 2^κ. -/
theorem ROYAL_COURT_SUCCESSOR_CHAIN_IFF (α : Type u) [Infinite α] (μ : Cardinal.{u}) :
    Nonempty ((μ.ord + 1).ToType ↪o Court α) ↔ μ ≤ (2 : Cardinal.{u}) ^ #α := by
  rw [ROYAL_COURT_CHAIN_SPECTRUM, ← Order.succ_eq_add_one, Order.succ_le_iff,
    Cardinal.ord_lt_ord, Order.lt_succ_iff]

/-- A chain of order type the initial ordinal of κ⁺⁺ always exists. -/
theorem ROYAL_COURT_DOUBLE_SUCCESSOR_CHAIN (α : Type u) [Infinite α] :
    Nonempty ((Order.succ (Order.succ (#α))).ord.ToType ↪o Court α) := by
  rw [ROYAL_COURT_CHAIN_SPECTRUM, Cardinal.ord_le_ord,
    Order.succ_le_iff, Order.lt_succ_iff, Order.succ_le_iff]
  exact Cardinal.cantor _

/-- Local GCH is equivalent to failure of the extra last point. -/
theorem ROYAL_COURT_GCH_AT (α : Type u) [Infinite α] :
    (2 : Cardinal.{u}) ^ #α = Order.succ (#α) ↔
      ¬ Nonempty (((Order.succ (Order.succ (#α))).ord + 1).ToType ↪o Court α) := by
  rw [ROYAL_COURT_SUCCESSOR_CHAIN_IFF, Order.succ_le_iff, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (Order.succ_le_iff.mpr (Cardinal.cantor _))⟩

/-- Universally quantified GCH in the chosen universe, using the order test
on every infinite coordinate type. -/
theorem ROYAL_COURT_GCH :
    (∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ → (2 : Cardinal.{u}) ^ κ = Order.succ κ) ↔
      ∀ (α : Type u) [Infinite α],
        ¬ Nonempty (((Order.succ (Order.succ (#α))).ord + 1).ToType ↪o Court α) := by
  constructor
  · intro h α hα
    exact (ROYAL_COURT_GCH_AT α).mp (h (#α) (Cardinal.aleph0_le_mk α))
  · intro h κ hκ
    letI : Infinite κ.out := Cardinal.infinite_iff.mpr (by rw [Cardinal.mk_out]; exact hκ)
    have he := (ROYAL_COURT_GCH_AT κ.out).mpr (h κ.out)
    rw [Cardinal.mk_out] at he
    exact he

end
end RoyalCourtContinuum
