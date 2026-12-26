import HLChan.Composite194.Spine.ArithmeticTransfer
import HLChan.Composite194.Spine.Twins

/-!
Hardy–Littlewood for the moving composite crossing criterion, the original
square grid, and the separate fixed-anchor criterion (194).
The grid results below are independent of WideRecovery and SignedComparison.
The latter two paper arguments have yet to be formalized.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def CHAN_GRID : Prop := ∀ k : ℕ, 2 ≤ k → GridAt k squareRaw

theorem CHAN_GRID_IFF_WX01 : CHAN_GRID ↔ ChanEndpoints.WX01 :=
  chan_iff_grid.symm.trans ChanEndpoints.CX_CHAN_MS_IFF_WX01

theorem HARDY_LITTLEWOOD_OF_CHAN_GRID (h : CHAN_GRID) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  ChanEndpoints.HARDY_LITTLEWOOD_OF_WX01 (CHAN_GRID_IFF_WX01.mp h)

theorem ARITH_194_IFF_WX01 (recover : WideRecovery) (compareRows : SignedComparison) :
    ARITH_194 ↔ ChanEndpoints.WX01 :=
  (arith_iff_chan recover compareRows).trans ChanEndpoints.CX_CHAN_MS_IFF_WX01

theorem HARDY_LITTLEWOOD_OF_194 (recover : WideRecovery) (compareRows : SignedComparison)
    (h : ARITH_194) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  ChanEndpoints.HARDY_LITTLEWOOD_OF_WX01 ((ARITH_194_IFF_WX01 recover compareRows).mp h)

/-- The arithmetic crossing criterion in both directions. -/
theorem COMPOSITE_CROSSING_IFF_CHAN : COMPOSITE_CROSSING ↔ CX_CHAN_MS :=
  composite_iff_crossing.trans crossing_iff_chan

/-- The separate fixed-anchor criterion still requires a comparison. -/
theorem ARITH_194_IFF_WX01_OF_COMPARE (c : ARITH_COMPARE) :
    ARITH_194 ↔ ChanEndpoints.WX01 :=
  (arith_iff_composite c).trans COMPOSITE_CROSSING_IFF_WX01

theorem HARDY_LITTLEWOOD_OF_194_OF_COMPARE (c : ARITH_COMPARE) (h : ARITH_194) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  HARDY_LITTLEWOOD_OF_COMPOSITE_CROSSING ((arith_iff_composite c).mp h)

#print axioms composite_support
#print axioms representative_transfer
#print axioms ratResidual_error
#print axioms discarded_uniform
#print axioms COMPOSITE_CROSSING_IFF_CHAN
#print axioms CROSSING_GRID_IFF_WX01
#print axioms COMPOSITE_CROSSING_IFF_WX01
#print axioms HARDY_LITTLEWOOD_OF_COMPOSITE_CROSSING
#print axioms gap_iff_discrepancy
#print axioms compare_iff_transfers
#print axioms ARITH_194_IFF_WX01_OF_COMPARE
#print axioms HARDY_LITTLEWOOD_OF_194_OF_COMPARE
#print axioms kernelJ_reconstruction
#print axioms kernelJ_mean
#print axioms le_headCut_iff_block
#print axioms numerator_eq
#print axioms twin_numerator
#print axioms twin_test_of_arith
#print axioms order_iff_grid
#print axioms pairSeed_iff_wide
#print axioms CHAN_GRID_IFF_WX01
#print axioms HARDY_LITTLEWOOD_OF_CHAN_GRID
#print axioms ARITH_194_IFF_WX01
#print axioms HARDY_LITTLEWOOD_OF_194

end MasterPackage.HardyLittlewood.Composite194
