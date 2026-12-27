import HLChan.PrimeRoot.Spine.Transfer

/-!
The energy can be computed without classifying large predecessors at all.
Only the excluded image matters. This identity is exact before taking limits.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def maskedValues (k : ℕ) : CellValues := fun t _ z =>
  cleanQ k (t ^ 2) (excluded t) (representative t z)

def MASKED_ROUGH : Prop :=
  ∀ k : ℕ, 2 ≤ k → QuotientBound k (cellEnergy k (maskedValues k))

theorem masked_energy {k t B : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hb : B ≤ t ^ 2) :
    cellEnergy k (maskedValues k) t B = cellEnergy k (balanceValues k) t B := by
  unfold cellEnergy
  refine congrArg (fun y : ℚ => (k.factorial : ℚ) * y) (Finset.sum_congr rfl ?_)
  intro z hz
  by_cases hm : multiplicity t B z = 0
  · simp [hm]
  have hw : (⟨z, 0⟩ : Ticket) ∈ tickets k t B :=
    Finset.mem_sigma.mpr ⟨hz, Finset.mem_range.mpr (Nat.pos_of_ne_zero hm)⟩
  have hs : representative t z ⊆ Finset.range (t ^ 2) :=
    (Finset.mem_powersetCard.mp (box_mono k hb (representative_mem hk hw))).1
  rw [maskedValues, balanceValues, correctionValues, deficitValues, clean_identity k ht hs]

theorem MASKED_ROUGH_IFF_BALANCE : MASKED_ROUGH ↔ ROOT_BALANCE := by
  constructor
  · intro h k hk j hj
    obtain ⟨N, hu⟩ := h k hk j hj
    refine ⟨N, ?_⟩
    intro t hn ht B hB hb hd
    have hu' := hu t hn ht B hB hb hd
    simp only [masked_energy hk ht hb] at hu'
    exact hu'
  · intro h k hk j hj
    obtain ⟨N, hu⟩ := h k hk j hj
    refine ⟨N, ?_⟩
    intro t hn ht B hB hb hd
    have hu' := hu t hn ht B hB hb hd
    simp only [← masked_energy hk ht hb] at hu'
    exact hu'

end MasterPackage.HardyLittlewood.PrimeRoot
