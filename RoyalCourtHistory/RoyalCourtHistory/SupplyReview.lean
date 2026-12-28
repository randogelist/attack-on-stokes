import RoyalCourtHistory.SymmetryCopies
import RoyalCourtHistory.Supply.Sharp
import RoyalCourtHistory.Supply.Consequences

/-! Native review of the two supply proofs and their applications.
The first two examples require exactly the original r1 interfaces.
The last two test both directions without a well-order assumption. -/
set_option autoImplicit false

example : RoyalCourtHistory.MarkerSupply := RoyalCourtHistory.BX40
example (I : Type) [LinearOrder I] : RoyalCourtHistory.HistorySupply I :=
  RoyalCourtHistory.BX70 I

section
open RoyalCourtHistory
example {I : Type} [LinearOrder I] (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → CourtClasses) (hs : CourtCoherent s) : CourtCopiesAbove (Set.range s) ∅ := by
  apply (ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING_ZFC hc s hs ∅).mpr
  exact (show (∅ : Set CourtClasses).Countable from Set.countable_empty).le_aleph0.trans
    Cardinal.aleph0_le_continuum

example {I : Type} [LinearOrder I] (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → CourtClasses) (hs : CourtCoherent s) : ¬ CourtCopiesAbove (Set.range s) Set.univ := by
  intro h
  have he := (ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING_ZFC hc s hs Set.univ).mp h
  rw [Cardinal.mk_univ,ROYAL_COURT_SYMMETRY_CARDINAL_ZFC] at he
  exact (not_le_of_gt (Cardinal.cantor Cardinal.continuum)) he

end

#print RoyalCourtHistory.WeakP
#print RoyalCourtHistory.Markers
#print RoyalCourtHistory.MarkerSupply
#print RoyalCourtHistory.Realizes
#print RoyalCourtHistory.Coherent
#print RoyalCourtHistory.HistorySupply
#print RoyalCourtHistory.Copies
#print RoyalCourtHistory.Supply.Relative
#print RoyalCourtHistory.CourtProper
#print RoyalCourtHistory.CourtCoherent
#print RoyalCourtHistory.CourtRealizes
#print RoyalCourtHistory.CourtCopiesAbove

#check RoyalCourtHistory.BX40
#check RoyalCourtHistory.BX40_markers
#check RoyalCourtHistory.ROYAL_COURT_SYMMETRY_CARDINAL_ZFC
#check RoyalCourtHistory.ROYAL_COURT_HISTORY_IFF_INFINITE_ZFC
#check RoyalCourtHistory.BX70_antichain
#check RoyalCourtHistory.BX70
#check RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_CARDINAL
#check RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_ORDER_ISOMORPHISM
#check RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_COPIES_ABOVE
#check RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_COPIES_ZFC
#check RoyalCourtHistory.Supply.BX40_finite_to_one
#check RoyalCourtHistory.Supply.BX40_bounded_iff
#check RoyalCourtHistory.Supply.BX40_cofinality
#check RoyalCourtHistory.Supply.BX40_least_unbounded
#check RoyalCourtHistory.Supply.BX40_chain
#check RoyalCourtHistory.Supply.BX70_cofinality
#check RoyalCourtHistory.Supply.BX70_chain
#check RoyalCourtHistory.Supply.chain_order_bound
#check RoyalCourtHistory.Supply.weak_no_free_suffix
#check RoyalCourtHistory.Supply.BX70_not_weak
#check RoyalCourtHistory.Supply.BX40_antichain_iff
#check RoyalCourtHistory.Supply.BX70_antichain_iff
#check RoyalCourtHistory.ROYAL_COURT_COPIES_ABOVE_IFF
#check RoyalCourtHistory.ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING_ZFC

#print axioms RoyalCourtHistory.Supply.makeMatrix
#print axioms RoyalCourtHistory.Supply.finLimit
#print axioms RoyalCourtHistory.Supply.start
#print axioms RoyalCourtHistory.Supply.finite_obstruction
#print axioms RoyalCourtHistory.Supply.select_rejections
#print axioms RoyalCourtHistory.Supply.separateStep
#print axioms RoyalCourtHistory.Supply.seqStep
#print axioms RoyalCourtHistory.Supply.simultaneous
#print axioms RoyalCourtHistory.Supply.column_bound
#print axioms RoyalCourtHistory.Supply.relative
#print axioms RoyalCourtHistory.Supply.construct
#print axioms RoyalCourtHistory.Supply.thin
#print axioms RoyalCourtHistory.Supply.makeForest
#print axioms RoyalCourtHistory.Supply.makeComponents
#print axioms RoyalCourtHistory.Supply.tower
#print axioms RoyalCourtHistory.Supply.extract_rows
#print axioms RoyalCourtHistory.Supply.exact_history
#print axioms RoyalCourtHistory.BX40
#print axioms RoyalCourtHistory.BX40_markers
#print axioms RoyalCourtHistory.ROYAL_COURT_SYMMETRY_CARDINAL_ZFC
#print axioms RoyalCourtHistory.ROYAL_COURT_HISTORY_IFF_INFINITE_ZFC
#print axioms RoyalCourtHistory.BX70_antichain
#print axioms RoyalCourtHistory.BX70
#print axioms RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_CARDINAL
#print axioms RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_ORDER_ISOMORPHISM
#print axioms RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_COPIES_ABOVE
#print axioms RoyalCourtHistory.ROYAL_COURT_OMEGA_ONE_COPIES_ZFC
#print axioms RoyalCourtHistory.Supply.BX40_finite_to_one
#print axioms RoyalCourtHistory.Supply.BX40_bounded_iff
#print axioms RoyalCourtHistory.Supply.BX40_cofinality
#print axioms RoyalCourtHistory.Supply.BX40_least_unbounded
#print axioms RoyalCourtHistory.Supply.BX40_chain
#print axioms RoyalCourtHistory.Supply.BX70_cofinality
#print axioms RoyalCourtHistory.Supply.BX70_chain
#print axioms RoyalCourtHistory.Supply.chain_order_bound
#print axioms RoyalCourtHistory.Supply.weak_no_free_suffix
#print axioms RoyalCourtHistory.Supply.BX70_not_weak
#print axioms RoyalCourtHistory.Supply.weakP_iff
#print axioms RoyalCourtHistory.Supply.strict_upper
#print axioms RoyalCourtHistory.Supply.range_antichain
#print axioms RoyalCourtHistory.CourtTransport.coherent
#print axioms RoyalCourtHistory.CourtTransport.transport
#print axioms RoyalCourtHistory.Supply.BX40_antichain_iff
#print axioms RoyalCourtHistory.Supply.BX70_antichain_iff
#print axioms RoyalCourtHistory.ROYAL_COURT_COPIES_ABOVE_IFF
#print axioms RoyalCourtHistory.ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING_ZFC
