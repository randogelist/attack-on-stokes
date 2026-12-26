import HLChan.Composite194.Spine.ArithmeticGap
import HLChan.Composite194.Spine.WideGrid

/-!
Give the exact remaining implication a formulation using only rational
cell sums and integer powers. The two alternatives at order two distinguish
the forward use of (194) from the reverse use of the crossing criterion.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def WideMoving : Prop := QuotientBound 2 (fun t B =>
  if t ^ 2 ≤ 4 * B then cellEnergy 2 (compositeValues 2) t B else 0)

/-- At the base order either family of wide boxes suffices. -/
def ARITH_COMPARE : Prop :=
  ∀ k : ℕ, 2 ≤ k → (Wide194 ∨ WideMoving) → (3 ≤ k → CompositeAt (k - 1)) → GapAt k

private theorem wide_diff (u v : ArrayRow) :
    wideGrid (diff u v) = diff (wideGrid u) (wideGrid v) := by
  funext t B s
  by_cases hw : t ^ 2 ≤ 4 * B <;> simp [wideGrid, diff, hw]

theorem wide_moving_iff_pairs : WideMoving ↔ WidePairs := by
  have h := wideGrid_bound (composite_transfer (k := 2) le_rfl)
  rw [wide_diff] at h
  refine Iff.trans ?_ ((grid_iff_of_diff h).symm.trans widePairs_iff_grid.symm)
  unfold WideMoving
  apply quotient_iff_grid
  intro t B _ _
  by_cases hw : t ^ 2 ≤ 4 * B
  · rw [if_pos hw, wideGrid, if_pos hw]
    exact cellEnergy_cast le_rfl _ t B
  · simp [wideGrid, hw, mass]

theorem wide_recovery_iff_moving : WideRecovery ↔ (Wide194 → WideMoving) := by
  have h := wide_moving_iff_pairs.trans pairSeed_iff_wide.symm
  exact ⟨fun f hw => h.mpr (f hw), fun f hw => h.mp (f hw)⟩

theorem recover_of_compare (h : ARITH_COMPARE) : WideRecovery := by
  intro hw
  have h₂ := h 2 le_rfl (Or.inl hw) (fun h₃ => False.elim (by omega))
  have hd := wideGrid_bound ((gap_iff_discrepancy le_rfl).mp h₂)
  change GridAt 2 (wideGrid (diff squareRaw (sample 2))) at hd
  rw [wide_diff] at hd
  have hp := (grid_iff_of_diff hd).mpr (wide194_iff_grid.mp hw)
  exact seed_of_wide (widePairs_iff_grid.mpr hp)

theorem signed_of_compare (h : ARITH_COMPARE) : SignedComparison := by
  intro k hk hp hprev
  apply (gap_iff_discrepancy hk).mp
  refine h k hk (Or.inr (wide_moving_iff_pairs.mpr hp)) ?_
  intro h₃
  exact (composite_iff_chan_order (k := k - 1) (by omega)).mpr (hprev h₃)

theorem compare_of_transfers (recover : WideRecovery) (hc : SignedComparison) :
    ARITH_COMPARE := by
  intro k hk hw hprev
  have hp : WidePairs := hw.elim (fun h => wide_of_seed (recover h)) wide_moving_iff_pairs.mp
  apply (gap_iff_discrepancy hk).mpr
  refine hc k hk hp ?_
  intro h₃
  exact (composite_iff_chan_order (k := k - 1) (by omega)).mp (hprev h₃)

theorem compare_iff_transfers :
    ARITH_COMPARE ↔ WideRecovery ∧ SignedComparison :=
  ⟨fun h => ⟨recover_of_compare h, signed_of_compare h⟩,
    fun h => compare_of_transfers h.1 h.2⟩

theorem arith_iff_composite (h : ARITH_COMPARE) : ARITH_194 ↔ COMPOSITE_CROSSING :=
  (arith_iff_chan (recover_of_compare h) (signed_of_compare h)).trans (composite_iff_crossing.trans crossing_iff_chan).symm

end MasterPackage.HardyLittlewood.Composite194
