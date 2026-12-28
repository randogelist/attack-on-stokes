import RoyalCourtWOB.Spine.BX04
import RoyalCourtWOB.Spine.DerivedCodes

/-! BX05. Exhibit the actual base and its upward closure on all current
subsets of ℕ, and recover the same witnesses inside the ramified class. -/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified
set_option autoImplicit false
noncomputable section

universe u v w

variable {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}
  {ι : Type u} [LinearOrder ι]
  {R : RequestCodes old Q N} {P : DigitOrder Q N} {G : DigitInterpretation P}

def towerBase (R : RequestCodes old Q N) (P : DigitOrder Q N) : Family :=
  levelBase (R.agenda.levels P old (oldOrder old))

theorem BX05_exact (R : RequestCodes old Q N)
    (h : Scheduled R.agenda P old (oldOrder old) G) (X : Set ℕ) :
    ∃ i, R.agenda.levels P old (oldOrder old) i ⊆ X ∨
      R.agenda.levels P old (oldOrder old) i ⊆ Xᶜ := h.contains_or_misses X

theorem BX05 (R : RequestCodes old Q N) (books : Vertex → TreeBook ι)
    (h : Scheduled R.agenda P old (oldOrder old) G) :
    let M := (fixedData R P books).universeClass
    let B := towerBase R P
    let U := generated B
    M (familyCode U) ∧ M (familyCode B) ∧ M (orderCode B (oldOrder old)) ∧
      Ultra U ∧ Free U ∧ IsBase B U ∧ OrdersBase B (oldOrder old) ∧
      DirectedFreeBase B ∧ DecidesSubsets B ∧ ObjectWob M := by
  let D := fixedData R P books
  have hb := D.range_internal (R.agenda.levels P old (oldOrder old)) rfl
  have hr := D.restricted_order _ hb
  obtain ⟨ho,hd,hs⟩ := h.level_properties
  exact ⟨D.fragment.projection.generated_mem hb,hb,hr,ultra_generated hd hs,
    free_generated hd.infinite,isBase_generated _,ho,hd,hs,
    h.object_wob D.fragment.projection hb hr⟩

theorem BX05_positive (R : RequestCodes old Q N) (books : Vertex → TreeBook ι)
    (h : Scheduled R.agenda P old (oldOrder old) G) :
    ObjectWob (fixedData R P books).universeClass := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hw⟩ := BX05 R books h
  exact hw

end
end RoyalCourtWOB.ProductModel
