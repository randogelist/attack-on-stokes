import RoyalCourtWOB.Spine.GenericLift

/-! Exact decisions by entire levels let us use their range as a base.
The positive conclusion here needs no Boolean closure of the old trace. -/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u v w

def levelBase {κ : Type u} (T : κ → Set ℕ) : Family := fun s => ∃ i, T i = s

variable {κ : Type u} [LinearOrder κ] {T : κ → Set ℕ}

theorem exact_base_of_levels
    (inf : ∀ i, (T i).Infinite)
    (desc : ∀ i j, i ≤ j → AlmostSubset (T j) (T i))
    (hit : ∀ t : Set ℕ, ∃ i, T i ⊆ t ∨ T i ⊆ tᶜ) :
    DirectedFreeBase (levelBase T) ∧ DecidesSubsets (levelBase T) := by
  have dec : DecidesSubsets (levelBase T) := by
    intro t
    obtain ⟨i, hi⟩ := hit t
    exact ⟨T i, ⟨i, rfl⟩, hi⟩
  refine ⟨⟨?_, ?_, ?_⟩, dec⟩
  · obtain ⟨i, _⟩ := hit Set.univ
    exact ⟨T i, i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact inf i
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hit (T i ∩ T j)
    rcases hk with h | h
    · exact ⟨T k, ⟨k, rfl⟩, h⟩
    · let m := max (max i j) k
      have him : i ≤ m := le_trans (le_max_left i j) (le_max_left _ _)
      have hjm : j ≤ m := le_trans (le_max_right i j) (le_max_left _ _)
      have hkm : k ≤ m := le_max_right _ _
      have hem : AlmostSubset (T m) ((T i ∩ T j) ∩ T k) :=
        ((desc i m him).inter (desc j m hjm)).inter (desc k m hkm)
      exfalso
      apply hem.infinite (inf m)
      apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
      intro n hn
      exact (h hn.2 hn.1).elim

namespace Scheduled

variable {Q : Type v} {N : Type w} {A : Agenda κ Q N} {P : DigitOrder Q N}
    {old : Family} {r : BaseRel} {G : DigitInterpretation P}
    (d : Scheduled A P old r G)

include d in
theorem level_properties :
    OrdersBase (levelBase (A.levels P old r)) r ∧
    DirectedFreeBase (levelBase (A.levels P old r)) ∧
    DecidesSubsets (levelBase (A.levels P old r)) := by
  have h := A.levels_eligible P old r d.order d.diagonals d.thin
  have sub : ∀ s, levelBase (A.levels P old r) s → old s := by
    rintro _ ⟨i, rfl⟩
    exact (h i).1
  constructor
  · exact
      { total := fun s t hs ht => d.order.total s t (sub _ hs) (sub _ ht)
        antisymm := fun s t hs ht => d.order.antisymm s t (sub _ hs) (sub _ ht)
        trans := fun s t z hs ht hz => d.order.trans s t z (sub _ hs) (sub _ ht) (sub _ hz)
        least := fun C hc hn => d.order.least C (fun s hs => sub s (hc s hs)) hn }
  · refine exact_base_of_levels (fun i => (h i).2.1) ?_ d.contains_or_misses
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | he
    · exact (h j).2.2.1 i hlt
    · subst j
      exact AlmostSubset.refl _

open Codes

include d in
theorem object_wob {M : Z → Prop} (cl : ProjectionClosed M)
    (hm : M (familyCode (levelBase (A.levels P old r))))
    (hr : M (orderCode (levelBase (A.levels P old r)) r)) :
    ObjectWob M := by
  obtain ⟨ho, hb, hd⟩ := d.level_properties
  have h : PreservedBase (house M) :=
    ⟨levelBase (A.levels P old r), r, hm, hr, cl.generated_mem hm, ho, hb, hd⟩
  exact wob_to_objects (ufWob_of_preserved h)

end Scheduled
end RoyalCourtWOB
