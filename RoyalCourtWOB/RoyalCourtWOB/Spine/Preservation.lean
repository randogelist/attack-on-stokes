import RoyalCourtWOB.Spine.Basic

/-!
The old base can remain a family in the house even when it ceases to be
upward closed among all subsets of ℕ. Its upward closure is a separate
object, whose membership in the house is an explicit hypothesis.
-/

namespace RoyalCourtWOB

set_option autoImplicit false

def generated (B : Family) : Family :=
  fun t => ∃ s, B s ∧ s ⊆ t

structure DirectedFreeBase (B : Family) : Prop where
  nonempty : ∃ s, B s
  infinite : Free B
  directed : ∀ s t, B s → B t → ∃ u, B u ∧ u ⊆ s ∩ t

/-- Every subset of ℕ contains a base member or misses one. -/
def DecidesSubsets (B : Family) : Prop :=
  ∀ t : Set ℕ, ∃ s, B s ∧ (s ⊆ t ∨ s ⊆ tᶜ)

def PreservedBase (M : House) : Prop :=
  ∃ (B : Family) (r : BaseRel),
    M.family B ∧ M.order B r ∧ M.family (generated B) ∧
    OrdersBase B r ∧ DirectedFreeBase B ∧ DecidesSubsets B

theorem isBase_generated (B : Family) : IsBase B (generated B) := by
  constructor
  · intro s hs
    exact ⟨s, hs, by intro x hx; exact hx⟩
  · intro t ht
    exact ht

theorem free_generated {B : Family} (h : Free B) : Free (generated B) := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := ht
  intro hfin
  exact h s hs (hfin.subset hst)

theorem proper_generated {B : Family} (h : DirectedFreeBase B) :
    Proper (generated B) where
  top := by
    obtain ⟨s, hs⟩ := h.nonempty
    exact ⟨s, hs, Set.subset_univ s⟩
  bottom := by
    intro he
    exact free_generated h.infinite ∅ he Set.finite_empty
  up := by
    intro s t hs hst
    obtain ⟨u, hu, hus⟩ := hs
    refine ⟨u, hu, ?_⟩
    intro x hx
    exact hst (hus hx)
  both := by
    intro s t hs ht
    obtain ⟨a, ha, haSub⟩ := hs
    obtain ⟨b, hb, hbt⟩ := ht
    obtain ⟨u, hu, hub⟩ := h.directed a b ha hb
    refine ⟨u, hu, ?_⟩
    intro x hx
    exact ⟨haSub (hub hx).1, hbt (hub hx).2⟩

theorem ultra_generated {B : Family} (h : DirectedFreeBase B)
    (d : DecidesSubsets B) : Ultra (generated B) where
  toProper := proper_generated h
  dichotomy := by
    intro t
    obtain ⟨s, hs, hd⟩ := d t
    rcases hd with hst | hst
    · exact Or.inl ⟨s, hs, hst⟩
    · exact Or.inr ⟨s, hs, hst⟩

theorem ufWob_of_preserved {M : House} (P : PreservedBase M) : UFWob M := by
  obtain ⟨B, r, hB, hr, hU, ho, hb, hd⟩ := P
  exact ⟨generated B, B, r, hU, hB, hr, ultra_generated hb hd,
    free_generated hb.infinite, isBase_generated B, ho⟩

/-! ### Passing from the old Boolean algebra to all subsets -/

/-- The old subsets form a Boolean subalgebra, and B is a free ultrafilter
on that algebra. Upward closure is required only for old supersets. -/
structure FreeTraceUltra (old B : Family) : Prop where
  oldTop : old Set.univ
  oldCompl : ∀ s, old s → old sᶜ
  oldInter : ∀ s t, old s → old t → old (s ∩ t)
  supported : ∀ s, B s → old s
  top : B Set.univ
  up : ∀ s t, B s → old t → s ⊆ t → B t
  both : ∀ s t, B s → B t → B (s ∩ t)
  dichotomy : ∀ s, old s → B s ∨ B sᶜ
  free : Free B

/-- Use the old ultrafilter's own decisions on old sets. Only the other
sets need a new witness. This disjunctive form needs no decision procedure
for membership in the old algebra. -/
def PreservesTrace (old B : Family) : Prop :=
  ∀ t : Set ℕ, old t ∨ ∃ s, B s ∧ (s ⊆ t ∨ s ⊆ tᶜ)

theorem generated_on_trace {old B : Family} (h : FreeTraceUltra old B)
    {t : Set ℕ} (ht : old t) : generated B t ↔ B t := by
  constructor
  · intro hg
    obtain ⟨s, hs, hst⟩ := hg
    exact h.up s t hs ht hst
  · exact (isBase_generated B).1 t

theorem preservedBase_of_trace {M : House} {old B : Family} {r : BaseRel}
    (hB : M.family B) (hr : M.order B r) (hU : M.family (generated B))
    (ho : OrdersBase B r) (h : FreeTraceUltra old B)
    (hp : PreservesTrace old B) : PreservedBase M := by
  have hb : DirectedFreeBase B :=
    { nonempty := ⟨Set.univ, h.top⟩
      infinite := h.free
      directed := fun s t hs ht => ⟨s ∩ t, h.both s t hs ht, by intro x hx; exact hx⟩ }
  refine ⟨B, r, hB, hr, hU, ho, hb, ?_⟩
  intro t
  rcases hp t with ht | hdec
  · rcases h.dichotomy t ht with hpos | hneg
    · exact ⟨t, hpos, Or.inl (by intro x hx; exact hx)⟩
    · exact ⟨tᶜ, hneg, Or.inr (by intro x hx; exact hx)⟩
  · exact hdec

end RoyalCourtWOB
