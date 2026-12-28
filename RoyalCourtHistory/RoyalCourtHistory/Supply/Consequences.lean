import RoyalCourtHistory.Supply.Chains
import RoyalCourtHistory.Supply.FiniteProjection

/-! Sharp unboundedness and the distinction between absolute and relative weak P points. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Classical Cardinal

theorem BX40_least_unbounded :
    (∃ B : Set Orbit, ¬ BddAbove B ∧ #B = Order.succ 𝔠) ∧
    ∀ B : Set Orbit, ¬ BddAbove B → Order.succ 𝔠 ≤ #B := by
  constructor
  · obtain ⟨c,hc,_⟩ := BX40_chain
    have h : #(Set.range c) = Order.succ 𝔠 :=
      (Cardinal.mk_range_eq c hc.injective).trans chain_index_card
    refine ⟨Set.range c,?_,h⟩
    intro hb
    have he := (BX40_bounded_iff _).mp hb
    rw [h] at he
    exact (not_le_of_gt (Order.lt_succ _)) he
  · intro B h
    exact Order.succ_le_of_lt (lt_of_not_ge (fun hb => h ((BX40_bounded_iff B).mpr hb)))

/-- A proper suffix represented by a free point prevents weak P separation
in the ambient remainder. The principal row alternative would factor the
entire point through the first projection. -/
theorem weak_no_free_suffix {P V : Point} (hp : WeakP P) (hv : Free V)
    (ht : Proper (cls V) (cls P)) : False := by
  have hlt := ht.lt
  obtain ⟨U,_,h⟩ := ht
  have hu' : cls U < cls P := by
    rw [h]
    exact prod_lt_of_free (cls U) hv
  rw [prod_cls] at h
  obtain ⟨f,hf⟩ := (cls_eq.mp h).1
  let Q (i : ℕ) := image V (fun k => f (pack i k))
  have ne (i : ℕ) : Q i ≠ P := by
    intro e
    have he : cls (Q i) ≤ cls V := cls_le.mpr ⟨_,push_image V (fun k => f (pack i k))⟩
    rw [e] at he
    exact (not_le_of_gt hlt) he
  obtain ⟨p,hp',hsep⟩ := hp.sep Q
  have hq : U.large (fun i => (Q i).large p) := (hf p).mp hp'
  have hc : U.large (fun i => ∃ j, (Q i).large (fun k => k = j)) :=
    U.mono hq (fun i hi =>
      (free_or_fixed (Q i)).resolve_left (fun hfree => hsep i hfree (ne i) hi))
  obtain ⟨g,hg⟩ := U.choose_ae (r := fun i j => (Q i).large (fun k => k = j)) hc
  apply (not_le_of_gt hu')
  apply cls_le.mpr
  refine ⟨g,?_⟩
  intro q
  refine (hf q).trans ?_
  change U.large (fun i => (Q i).large q) ↔ U.large (fun i => q (g i))
  exact U.congr (U.mono hg (fun i hi => (Q i).at_value hi q))

theorem BX70_not_weak {I : Type} [LinearOrder I] (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) {P : Point}
    (hP : Realizes (Set.range s) (cls P)) : ¬ WeakP P := by
  let a := thin hc
  obtain ⟨j,_⟩ := a.above ∅ Set.countable_empty
  obtain ⟨i,hi⟩ := a.pos j
  have h : Proper (s i) (s (a.idx j)) := (hs _ _).mpr ⟨i,hi,rfl⟩
  obtain ⟨V,hv,he⟩ := free_of_proper h
  exact fun hp => weak_no_free_suffix hp hv ((hP _).mp ⟨a.idx j,he.symm⟩)

end
end RoyalCourtHistory.Supply
