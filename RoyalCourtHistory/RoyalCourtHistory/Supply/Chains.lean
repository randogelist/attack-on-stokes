import RoyalCourtHistory.Supply.Bounds

/-! The largest possible order type of a well-ordered increasing chain.
Each proper initial segment has at most continuum many elements. This
both permits the recursion and rules out any larger ordinal. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Cardinal

abbrev ChainIndex : Type := (Order.succ Cardinal.continuum).ord.ToType

theorem chain_index_card : Cardinal.mk ChainIndex = Order.succ 𝔠 :=
  Cardinal.mk_ord_toType (Order.succ 𝔠)

theorem chain_index_order :
    Ordinal.type (α := ChainIndex) (· < ·) = (Order.succ 𝔠).ord :=
  Ordinal.type_toType _

theorem chain_index_initial (i : ChainIndex) : #(Set.Iio i) ≤ 𝔠 := by
  have ht : (Cardinal.mk ChainIndex).ord = Ordinal.type (α := ChainIndex) (· < ·) := by
    rw [chain_index_card, chain_index_order]
  exact Order.lt_succ_iff.mp ((Cardinal.mk_Iio_lt i ht).trans_eq chain_index_card)

/-- For each new vertex we only need one strict upper bound in P of
the earlier values, including the empty set at the first vertex. -/
theorem chain_of_strict_upper (P : Orbit → Prop)
    (upper : ∀ B : Set Orbit, #B ≤ 𝔠 → ∃ x, P x ∧ ∀ u ∈ B, u < x) :
    ∃ c : ChainIndex → Orbit, StrictMono c ∧ ∀ i, P (c i) := by
  have stage (i : ChainIndex) (prev : ∀ j, j < i → Orbit) :
      ∃ x, P x ∧ ∀ j (h : j < i), prev j h < x := by
    let g : Set.Iio i → Orbit := fun j => prev j.val j.property
    have hg : #(Set.range g) ≤ 𝔠 := Cardinal.mk_range_le.trans (chain_index_initial i)
    obtain ⟨x,hx,high⟩ := upper (Set.range g) hg
    exact ⟨x,hx,fun j h => high (prev j h) ⟨⟨j,h⟩,rfl⟩⟩
  let op (i : ChainIndex) (prev : ∀ j, j < i → Orbit) := Classical.choose (stage i prev)
  have wf : WellFounded ((· < ·) : ChainIndex → ChainIndex → Prop) := wellFounded_lt
  let c : ChainIndex → Orbit := wf.fix (C := fun _ => Orbit) op
  have hc (i : ChainIndex) : P (c i) ∧ ∀ j, j < i → c j < c i := by
    have he : c i = op i (fun j _ => c j) := wf.fix_eq (C := fun _ => Orbit) op i
    rw [he]
    exact Classical.choose_spec (stage i (fun j _ => c j))
  refine ⟨c,?_,fun i => (hc i).1⟩
  intro i j h
  exact (hc j).2 i h

theorem BX40_chain :
    ∃ c : ChainIndex → Orbit, StrictMono c ∧ ∀ i, ∃ U, WeakP U ∧ cls U = c i := by
  refine chain_of_strict_upper (fun x => ∃ U, WeakP U ∧ cls U = x) ?_
  intro B hB
  obtain ⟨m,hm⟩ := BX40 B (hB.trans_eq Cardinal.mk_set_nat.symm)
  exact ⟨cls (m.pt ∅),⟨m.pt ∅,m.weak ∅,rfl⟩,hm ∅⟩

theorem BX70_chain {I : Type} [LinearOrder I] (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) :
    ∃ c : ChainIndex → Orbit, StrictMono c ∧ ∀ i, Realizes (Set.range s) (c i) := by
  refine chain_of_strict_upper (Realizes (Set.range s)) ?_
  intro B hB
  obtain ⟨F,hF,_,high⟩ := BX70_antichain hc s hs B (hB.trans_eq Cardinal.mk_set_nat.symm)
  exact ⟨F ∅,hF ∅,high ∅⟩

theorem chain_initial_bound {I : Type} [LinearOrder I] {c : I → Orbit}
    (h : StrictMono c) (i : I) : #(Set.Iio i) ≤ 𝔠 := by
  let B : Set Orbit := {x | x ≤ c i}
  let g : Set.Iio i → ↥B := fun j => ⟨c j.val,(h j.property).le⟩
  have hg : Function.Injective g := by
    intro j k he
    have hk : c j.val = c k.val := congrArg Subtype.val he
    exact Subtype.ext (h.injective hk)
  exact (Cardinal.mk_le_of_injective hg).trans (cone_bound B (c i) (fun _ hx => hx))

/-- If the type were larger, the element of rank 𝔠⁺ would itself
bound a set of 𝔠⁺ distinct earlier values. -/
theorem chain_order_bound {I : Type} [LinearOrder I] [WellFoundedLT I] {c : I → Orbit}
    (h : StrictMono c) :
    Ordinal.type (α := I) (· < ·) ≤ (Order.succ 𝔠).ord := by
  by_contra hn
  obtain ⟨i,hi⟩ := Ordinal.typein_surj (α := I) (· < ·) (lt_of_not_ge hn)
  have hb : (Ordinal.typein (α := I) (· < ·) i).card ≤ 𝔠 := by
    rw [Ordinal.card_typein]
    exact chain_initial_bound h i
  rw [hi,Cardinal.card_ord] at hb
  exact (not_le_of_gt (Order.lt_succ _)) hb

end
end RoyalCourtHistory.Supply
