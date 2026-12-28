import RoyalCourtHistory.Supply.Bounds

/-! Sharp versions of BX40 and BX70 with set-valued antichains.
The same upper bound on the number of constraints is necessary for even
one common upper bound. An arbitrary history has its own separate test. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section
open scoped Cardinal

namespace Supply

/-- Turn the indexed family into an actual set of distinct types. -/
theorem range_antichain (f : Labels → Orbit)
    (h : ∀ ⦃i j⦄, i ≠ j → ¬ f i ≤ f j) :
    IsAntichain (· ≤ ·) (Set.range f) ∧ #(Set.range f) = 2 ^ 𝔠 := by
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hn
    exact h hn e.le
  refine ⟨?_,(Cardinal.mk_range_eq f hinj).trans labels_cardinal⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
  have hi : i ≠ j := fun e => hn (congrArg f e)
  exact h hi

private theorem small_of_family {A B : Set Orbit} (hc : #A = 2 ^ 𝔠)
    (h : ∀ x ∈ A, ∀ b ∈ B, b < x) : #B ≤ 𝔠 := by
  have he : Cardinal.mk Labels = #A := labels_cardinal.trans hc.symm
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let a : ↥A := e ∅
  exact cone_bound B a.val (fun b hb => (h a.val a.property b hb).le)

theorem BX40_antichain_iff (B : Set Orbit) :
    (∃ A : Set Orbit, IsAntichain (· ≤ ·) A ∧ #A = 2 ^ 𝔠 ∧
      (∀ x ∈ A, ∃ U, WeakP U ∧ cls U = x) ∧ (∀ x ∈ A, ∀ b ∈ B, b < x)) ↔
      #B ≤ 𝔠 := by
  constructor
  · rintro ⟨_,_,hc,_,h⟩
    exact small_of_family hc h
  · intro hb
    obtain ⟨m,hm⟩ := BX40 B (hb.trans_eq idx_size.symm)
    let f (i : Labels) := cls (m.pt i)
    obtain ⟨ha,hc⟩ := range_antichain f (fun {i j} hn h => m.avoid hn (cls_le.mp h))
    refine ⟨Set.range f,ha,hc,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨m.pt i,m.weak i,rfl⟩
    · rintro _ ⟨i,rfl⟩
      exact hm i

theorem BX70_antichain_iff {I : Type} [LinearOrder I] (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) (B : Set Orbit) :
    (∃ A : Set Orbit, IsAntichain (· ≤ ·) A ∧ #A = 2 ^ 𝔠 ∧
      A ⊆ InHistory (Set.range s) ∧ (∀ x ∈ A, ∀ b ∈ B, b < x)) ↔
      #B ≤ 𝔠 := by
  constructor
  · rintro ⟨_,_,hcard,_,h⟩
    exact small_of_family hcard h
  · intro hb
    obtain ⟨f,hf,ha,high⟩ := BX70_antichain hc s hs B (hb.trans_eq idx_size.symm)
    obtain ⟨hpair,hcard⟩ := range_antichain f ha
    refine ⟨Set.range f,hpair,hcard,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact hf i
    · rintro _ ⟨i,rfl⟩
      exact high i

end Supply

/-- For an arbitrary prescribed history, infinitely many realizations and
a small family of bounds are individually necessary and jointly sufficient. -/
theorem ROYAL_COURT_COPIES_ABOVE_IFF (p B : Set Orbit) :
    (∃ G : Labels → Orbit ↪o Orbit, Copies p G ∧
      (∀ i x, ∀ u ∈ B, u < G i x) ∧
      ∃ R : UnionOf G → Orbit, StrictMono R ∧ ∀ i x, R (enter G i x) = x) ↔
    (InHistory p).Infinite ∧ #B ≤ 𝔠 := by
  constructor
  · rintro ⟨G,hG,high,_⟩
    let x := cls (Supply.principalAt 0)
    exact ⟨(ROYAL_COURT_HISTORY_IFF_INFINITE_ZFC p).mpr ⟨G ∅,hG.1 ∅⟩,
      Supply.cone_bound B (G ∅ x) (fun u hu => (high ∅ x u hu).le)⟩
  · rintro ⟨hp,hb⟩
    exact ROYAL_COURT_COPIES_ABOVE hp BX40 B (hb.trans_eq Supply.idx_size.symm)

end
end RoyalCourtHistory
