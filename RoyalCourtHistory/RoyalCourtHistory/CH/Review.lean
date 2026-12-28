import RoyalCourtHistory.CH.main

/-! Check both directions using the symmetry quotient, the exact history
predicate and the literal order-embedding type. -/
set_option autoImplicit false
open RoyalCourtHistory
open scoped Cardinal

section
variable {I : Type} [LinearOrder I]
variable (hc : Order.cof I = Cardinal.aleph 1)
variable (s : I → CourtClasses) (hs : CourtCoherent s)
include hc hs

/- Test the endpoint immediately before the extra point. -/
example : Nonempty ((Ordinal.omega.{0} 2).ToType ↪o
    {x : CourtClasses // CourtRealizes (Set.range s) x}) :=
  ROYAL_COURT_OMEGA_TWO_CHAIN hc s hs

example (h : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬ CourtHasChain (Set.range s) (Ordinal.omega 2 + 1) :=
  (ROYAL_COURT_CH_IFF_NO_OMEGA_TWO_PLUS_ONE hc s hs).mp h

example (h : ¬ CourtHasChain (Set.range s) (Ordinal.omega 2 + 1)) :
    Cardinal.continuum.{0} = Cardinal.aleph 1 :=
  (ROYAL_COURT_CH_IFF_NO_OMEGA_TWO_PLUS_ONE hc s hs).mpr h

example (h : Cardinal.continuum.{0} ≠ Cardinal.aleph 1) :
    Nonempty ((Ordinal.omega.{0} 2 + 1).ToType ↪o
      {x : CourtClasses // CourtRealizes (Set.range s) x}) :=
  (ROYAL_COURT_NOT_CH_IFF_OMEGA_TWO_PLUS_ONE hc s hs).mp h

example (e : (Ordinal.omega.{0} 2 + 1).ToType ↪o
    {x : CourtClasses // CourtRealizes (Set.range s) x}) :
    Cardinal.aleph.{0} 1 < 𝔠 :=
  (ROYAL_COURT_OMEGA_TWO_PLUS_ONE_IFF hc s hs).mp ⟨e⟩

/- The maximal ordinal itself remains attainable. -/
example : CourtHasChain (Set.range s) (Order.succ 𝔠).ord :=
  (ROYAL_COURT_HISTORY_CHAIN_IFF hc s hs _).mpr le_rfl

end

#print RoyalCourtHistory.CourtCoherent
#print RoyalCourtHistory.CourtRealizes
#print RoyalCourtHistory.CourtHistoryFiber
#print RoyalCourtHistory.CourtHasChain

#check RoyalCourtHistory.Supply.BX70_chain
#check RoyalCourtHistory.Supply.chain_order_bound
#check RoyalCourtHistory.ROYAL_COURT_HISTORY_CHAIN_IFF
#check RoyalCourtHistory.ROYAL_COURT_OMEGA_TWO_CHAIN
#check RoyalCourtHistory.ROYAL_COURT_OMEGA_TWO_PLUS_ONE_IFF
#check RoyalCourtHistory.ROYAL_COURT_NOT_CH_IFF_OMEGA_TWO_PLUS_ONE
#check RoyalCourtHistory.ROYAL_COURT_CH_IFF_NO_OMEGA_TWO_PLUS_ONE

#print axioms RoyalCourtHistory.ChainCriterion.omega_two_eq
#print axioms RoyalCourtHistory.ChainCriterion.omega_two_le
#print axioms RoyalCourtHistory.ChainCriterion.omega_two_plus_one_le_iff
#print axioms RoyalCourtHistory.ChainCriterion.aleph_one_lt_iff_not_ch
#print axioms RoyalCourtHistory.ChainCriterion.realizes_symm
#print axioms RoyalCourtHistory.ChainCriterion.bound
#print axioms RoyalCourtHistory.ChainCriterion.realize
#print axioms RoyalCourtHistory.ROYAL_COURT_HISTORY_CHAIN_IFF
#print axioms RoyalCourtHistory.ROYAL_COURT_OMEGA_TWO_CHAIN
#print axioms RoyalCourtHistory.ROYAL_COURT_OMEGA_TWO_PLUS_ONE_IFF
#print axioms RoyalCourtHistory.ROYAL_COURT_NOT_CH_IFF_OMEGA_TWO_PLUS_ONE
#print axioms RoyalCourtHistory.ROYAL_COURT_CH_IFF_NO_OMEGA_TWO_PLUS_ONE
