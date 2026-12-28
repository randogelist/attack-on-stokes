import RoyalCourtHistory.Supply.Forest

/-! BX68. Pass from an arbitrary input order of cofinality ℵ₁ to a
strictly increasing cofinal sequence with countable predecessor sets.
The choice at each stage also skips the least element of the input. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

abbrev Stages : Type := (Cardinal.aleph 1).ord.ToType

structure Thin (I : Type) [LinearOrder I] where
  cnt : ∀ j : Stages, (Set.Iio j).Countable
  code : Stages ↪ Set ℕ
  idx : Stages → I
  inc : StrictMono idx
  pos : ∀ j, ∃ i, i < idx j
  high : ∀ i, ∃ j, i < idx j
  above : ∀ s : Set Stages, s.Countable → ∃ j, ∀ k ∈ s, k < j

variable {I : Type} [LinearOrder I]

theorem stages_card : Cardinal.mk Stages = Cardinal.aleph 1 :=
  Cardinal.mk_ord_toType (Cardinal.aleph 1)

theorem stages_countable (j : Stages) : (Set.Iio j).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h : (Cardinal.mk Stages).ord = Ordinal.type (α := Stages) (· < ·) := by
    rw [stages_card]
    exact (Ordinal.type_toType _).symm
  exact (Cardinal.mk_Iio_lt j h).trans_eq stages_card

def stageCode : Stages ↪ Set ℕ := by
  have h : Cardinal.mk Stages ≤ Cardinal.mk (Set ℕ) := by
    rw [stages_card,Cardinal.mk_set_nat]
    exact Cardinal.aleph_one_le_continuum
  exact Classical.choice ((Cardinal.le_def _ _).mp h)

/-- Every countable subset admits a strict upper bound. -/
theorem high_countable (hc : Order.cof I = Cardinal.aleph 1)
    (s : Set I) (hs : s.Countable) : ∃ i, ∀ k ∈ s, k < i := by
  by_contra hn
  have he : Order.cof I ≤ Cardinal.mk ↥s := by
    apply Order.cof_le
    intro i
    by_contra hb
    exact hn ⟨i,fun k hk => lt_of_not_ge (fun h => hb ⟨k,hk,h⟩)⟩
  rw [hc] at he
  exact (not_lt_of_ge he) (Cardinal.lt_aleph_one_iff.mpr hs.le_aleph0)

namespace ThinBuilder

private def earlier (g : Stages → I) (j : Stages) (prev : ∀ i, i < j → I) : Set I :=
  insert (g j) (Set.range (fun a : Set.Iio j => prev a.val a.property))

private theorem existsNext (hc : Order.cof I = Cardinal.aleph 1)
    (g : Stages → I) (j : Stages) (prev : ∀ i, i < j → I) :
    ∃ b, ∀ a ∈ earlier g j prev, a < b := by
  letI : Countable ↥(Set.Iio j) := (stages_countable j).to_subtype
  exact high_countable hc _ ((Set.countable_range
    (fun a : Set.Iio j => prev a.val a.property)).insert (g j))

private def nextAt (hc : Order.cof I = Cardinal.aleph 1)
    (g : Stages → I) (j : Stages) (prev : ∀ i, i < j → I) : I :=
  Classical.choose (existsNext hc g j prev)

private def climb (hc : Order.cof I = Cardinal.aleph 1) (g : Stages → I) : Stages → I :=
  wellFounded_lt.fix (C := fun _ : Stages => I) (nextAt hc g)

private theorem climb_spec (hc : Order.cof I = Cardinal.aleph 1)
    (g : Stages → I) (j : Stages) :
    ∀ a ∈ earlier g j (fun i _ => climb hc g i), a < climb hc g j := by
  have eq : climb hc g j = nextAt hc g j (fun i _ => climb hc g i) :=
    wellFounded_lt.fix_eq (C := fun _ : Stages => I) (nextAt hc g) j
  intro a ha
  rw [eq]
  exact Classical.choose_spec (existsNext hc g j (fun i _ => climb hc g i)) a ha

private theorem sequence (hc : Order.cof I = Cardinal.aleph 1) :
    ∃ f : Stages → I, StrictMono f ∧ (∀ j, ∃ i, i < f j) ∧ (∀ i, ∃ j, i < f j) := by
  obtain ⟨s,hs,hs'⟩ := Order.exists_cof_eq I
  obtain ⟨e⟩ := Cardinal.eq.mp (stages_card.trans (hs'.trans hc).symm)
  let g : Stages → I := fun j => (e j).val
  have hg (j : Stages) : g j < climb hc g j := climb_spec hc g j _ (Or.inl rfl)
  refine ⟨climb hc g,?_,fun j => ⟨g j,hg j⟩,?_⟩
  · intro j k hjk
    exact climb_spec hc g k _ (Or.inr ⟨⟨j,hjk⟩,rfl⟩)
  · intro i
    obtain ⟨a,ha,hia⟩ := hs i
    obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
    have hga : g j = a := congrArg Subtype.val hj
    exact ⟨j,lt_of_le_of_lt hia (hga ▸ hg j)⟩

end ThinBuilder

/-- Only cofinality and linearity are used to thin the input order. -/
def thin (hc : Order.cof I = Cardinal.aleph 1) : Thin I := by
  let f := Classical.choose (ThinBuilder.sequence hc)
  have hf : StrictMono f ∧ (∀ j, ∃ i, i < f j) ∧ (∀ i, ∃ j, i < f j) :=
    Classical.choose_spec (ThinBuilder.sequence hc)
  refine ⟨stages_countable,stageCode,f,hf.1,hf.2.1,hf.2.2,?_⟩
  intro s hs
  obtain ⟨b,hb⟩ := high_countable hc _ (hs.image f)
  obtain ⟨j,hj⟩ := hf.2.2 b
  exact ⟨j,fun k hk => hf.1.lt_iff_lt.mp (lt_trans (hb (f k) ⟨k,hk,rfl⟩) hj)⟩

end
end RoyalCourtHistory.Supply
