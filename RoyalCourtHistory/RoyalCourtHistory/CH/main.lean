import RoyalCourtHistory.CH.Spine.Chains
import RoyalCourtHistory.CH.Spine.Threshold

/-! The continuum hypothesis as an obstruction to appending one last
element to a chain of type ω₂ in a prescribed Royal Court history. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section
open scoped Cardinal

variable {I : Type} [LinearOrder I]

/-- Every ordinal up to and including the initial ordinal of 𝔠⁺ occurs. -/
theorem ROYAL_COURT_HISTORY_CHAIN_IFF
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → CourtClasses)
    (hs : CourtCoherent s) (α : Ordinal.{0}) :
    CourtHasChain (Set.range s) α ↔ α ≤ (Order.succ 𝔠).ord :=
  ⟨ChainCriterion.bound, ChainCriterion.realize hc s hs⟩

/-- A chain of order type ω₂ exists without assuming CH or its negation. -/
theorem ROYAL_COURT_OMEGA_TWO_CHAIN
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → CourtClasses)
    (hs : CourtCoherent s) :
    CourtHasChain (Set.range s) (Ordinal.omega 2) :=
  (ROYAL_COURT_HISTORY_CHAIN_IFF hc s hs _).mpr ChainCriterion.omega_two_le

/-- The additional last element is precisely the strict continuum inequality. -/
theorem ROYAL_COURT_OMEGA_TWO_PLUS_ONE_IFF
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → CourtClasses)
    (hs : CourtCoherent s) :
    CourtHasChain (Set.range s) (Ordinal.omega 2 + 1) ↔
      Cardinal.aleph.{0} 1 < 𝔠 :=
  (ROYAL_COURT_HISTORY_CHAIN_IFF hc s hs _).trans ChainCriterion.omega_two_plus_one_le_iff

/-- The positive embedding form of the equivalence. -/
theorem ROYAL_COURT_NOT_CH_IFF_OMEGA_TWO_PLUS_ONE
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → CourtClasses)
    (hs : CourtCoherent s) :
    (¬ (Cardinal.continuum.{0} = Cardinal.aleph 1)) ↔
      CourtHasChain (Set.range s) (Ordinal.omega 2 + 1) :=
  ((ROYAL_COURT_OMEGA_TWO_PLUS_ONE_IFF hc s hs).trans
    ChainCriterion.aleph_one_lt_iff_not_ch).symm

/-- CH holds iff no chain of type ω₂ + 1 embeds in the exact history.
The right side uses ordinal addition and the inherited symmetry order. -/
theorem ROYAL_COURT_CH_IFF_NO_OMEGA_TWO_PLUS_ONE
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → CourtClasses)
    (hs : CourtCoherent s) :
    ((2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.aleph 1) ↔
      ¬ Nonempty ((Ordinal.omega.{0} 2 + 1).ToType ↪o
        {x : CourtClasses // CourtRealizes (Set.range s) x}) := by
  have he := ROYAL_COURT_NOT_CH_IFF_OMEGA_TWO_PLUS_ONE hc s hs
  constructor
  · intro hCH hchain
    exact (he.mpr hchain) hCH
  · intro hnone
    by_contra hn
    exact hnone (he.mp hn)

end
end RoyalCourtHistory
