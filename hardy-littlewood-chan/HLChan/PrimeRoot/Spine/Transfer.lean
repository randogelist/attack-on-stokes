import HLChan.PrimeRoot.Spine.Rows

/-! Any removal of at most 2t distinct entry values per representative
preserves the Chan criterion. Specialize to the small successor image. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def correctionValues (k : ℕ) : CellValues := fun t _ z =>
  correction k t (representative t z)

def deficitValues (k : ℕ) : CellValues := fun t _ z =>
  deficit k t (representative t z)

def balanceValues (k : ℕ) : CellValues := fun t B z =>
  correctionValues k t B z - deficitValues k t B z

def BalanceAt (k : ℕ) : Prop := QuotientBound k (cellEnergy k (balanceValues k))

def ROOT_BALANCE : Prop := ∀ k : ℕ, 2 ≤ k → BalanceAt k

def SmallDeletion (k : ℕ) (U : CellValues) : Prop :=
  ∀ t B : ℕ, 2 ≤ t → B ≤ t ^ 2 → ∀ w ∈ tickets k t B,
    ∃ S : Finset ℕ, S.card ≤ 2 * t ∧
      U t B w.1 = cleanQ k (t ^ 2) S (representative t w.1)

variable {k : ℕ}

theorem deletion_transfer (hk : 2 ≤ k) (U : CellValues) (hU : SmallDeletion k U) :
    GridAt k (diff (repRaw k) (extendQ k U)) := by
  refine grid_of_pointwise (D := 16) (by norm_num) ?_
  intro ε he
  filter_upwards [clean_uniform k hk ε he, eventually_ge_atTop (2 : ℕ)] with t hu ht
  intro B _ hb s _
  unfold diff repRaw extendQ
  by_cases hm : s ∈ (tickets k t B).image (pack t)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨S, hS, heq⟩ := hU t B ht hb w hw
    rw [spread_pack _ hw, spread_pack _ hw, heq]
    exact hu S hS _ (box_mono k hb (representative_mem hk hw))
  · rw [spread_outside _ hm, spread_outside _ hm, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem deletion_iff_chan_order (hk : 2 ≤ k) (U : CellValues) (hU : SmallDeletion k U) :
    QuotientBound k (cellEnergy k U) ↔ ChanAt k :=
  (cell_quotient hk U).trans
    ((grid_iff_of_diff (deletion_transfer hk U hU)).symm.trans (representative_iff_chan hk))

theorem balance_deletion (hk : 2 ≤ k) : SmallDeletion k (balanceValues k) := by
  intro t B ht hb w hw
  have hs := (Finset.mem_powersetCard.mp (box_mono k hb (representative_mem hk hw))).1
  exact ⟨excluded t, excluded_card t ht, (clean_identity k ht hs).symm⟩

theorem balance_iff_chan_order (hk : 2 ≤ k) : BalanceAt k ↔ ChanAt k :=
  deletion_iff_chan_order hk (balanceValues k) (balance_deletion hk)

theorem balance_iff_composite_order (hk : 2 ≤ k) : BalanceAt k ↔ CompositeAt k :=
  (balance_iff_chan_order hk).trans (composite_iff_chan_order hk).symm

theorem ROOT_BALANCE_IFF_203 : ROOT_BALANCE ↔ COMPOSITE_CROSSING :=
  ⟨fun h k hk => (balance_iff_composite_order hk).mp (h k hk),
   fun h k hk => (balance_iff_composite_order hk).mpr (h k hk)⟩

end MasterPackage.HardyLittlewood.PrimeRoot
