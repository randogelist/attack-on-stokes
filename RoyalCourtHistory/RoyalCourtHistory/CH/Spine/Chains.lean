import RoyalCourtHistory.Supply.Chains
import RoyalCourtHistory.SymmetryCopies

/-! Restrict a maximal chain and transfer each point back to the exact
history in the quotient of normalized colorings. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section
open scoped Cardinal

/-- The full set of symmetry classes with precisely the given proper factors. -/
abbrev CourtHistoryFiber (p : Set CourtClasses) :=
  {x : CourtClasses // CourtRealizes p x}

/-- An ordinal order-embeds into the exact history, with its inherited order. -/
def CourtHasChain (p : Set CourtClasses) (α : Ordinal.{0}) : Prop :=
  Nonempty (α.ToType ↪o CourtHistoryFiber p)

namespace ChainCriterion
variable {I : Type}

/-- Transport the exact list of proper factors through the quotient isomorphism. -/
theorem realizes_symm (s : I → CourtClasses) (u : Orbit)
    (hu : Realizes (Set.range (fun i => courtOrderIso (s i))) u) :
    CourtRealizes (Set.range s) (courtOrderIso.symm u) := by
  intro t
  change t ∈ Set.range s ↔ Proper (courtOrderIso t) (courtOrderIso (courtOrderIso.symm u))
  rw [courtOrderIso.apply_symm_apply, ← hu (courtOrderIso t)]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,courtOrderIso.injective hi⟩

/-- Every history inherits the ambient upper bound, without coherence assumptions. -/
theorem bound {p : Set CourtClasses} {α : Ordinal.{0}} (h : CourtHasChain p α) :
    α ≤ (Order.succ 𝔠).ord := by
  obtain ⟨e⟩ := h
  have hm : StrictMono (fun i : α.ToType => courtOrderIso (e i).val) := by
    intro i j hij
    exact courtOrderIso.strictMono (show (e i).val < (e j).val from e.strictMono hij)
  have hb := Supply.chain_order_bound hm
  rw [Ordinal.type_toType] at hb
  exact hb

/-- Restrict BX70's chain along an embedding of the smaller ordinal.
The dependent codomain records exact realization at every index. -/
theorem realize [LinearOrder I] (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → CourtClasses) (hs : CourtCoherent s) {α : Ordinal.{0}}
    (h : α ≤ (Order.succ 𝔠).ord) : CourtHasChain (Set.range s) α := by
  have ht : Ordinal.type (α := α.ToType) (· < ·) ≤
      Ordinal.type (α := Supply.ChainIndex) (· < ·) := by
    rw [Ordinal.type_toType, Supply.chain_index_order]
    exact h
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp ht
  obtain ⟨c,hm,hr⟩ := Supply.BX70_chain hc (fun i => courtOrderIso (s i))
    (CourtTransport.coherent hs)
  let F : α.ToType → CourtHistoryFiber (Set.range s) :=
    fun i => ⟨courtOrderIso.symm (c (e i)), realizes_symm s _ (hr (e i))⟩
  have hF : StrictMono F := by
    intro i j hij
    have hij' : e i < e j := e.map_rel_iff.mpr hij
    change courtOrderIso.symm (c (e i)) < courtOrderIso.symm (c (e j))
    exact courtOrderIso.symm.strictMono (hm hij')
  exact ⟨OrderEmbedding.ofStrictMono F hF⟩

end ChainCriterion
end
end RoyalCourtHistory
