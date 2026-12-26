import HLChan.Spine.Convergence
import HLChan.Spine.Limit
import HLChan.Spine.Singleton

/-!
# The first Hardy–Littlewood conjecture conditional on Chan's Conjecture 2

The assumption is an ordinary theorem argument. The Euler product and
the singleton case are discharged here, before applying the existing
weighted-to-ordinary count theorem.
-/

set_option autoImplicit false
noncomputable section

open MasterPackage.ChallengerDefinitions

namespace MasterPackage.HardyLittlewood

/-- All fixed nonempty admissible shift patterns, including the singleton. -/
theorem CX_CHAN_MS_TO_WEIGHTED (h : CX_CHAN_MS) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture := by
  intro H hne hadm
  have hp : 0 < H.shifts.card := Finset.card_pos.mpr hne
  by_cases hc : H.shifts.card = 1
  · exact singleton_fixed_shift H hc
  · have hk : 2 ≤ H.shifts.card := by omega
    exact ⟨shiftSeries_converges H hadm, chan_weighted_limit h H hk⟩

/-- Ordinary prime counts with a convergent, positive singular series. -/
theorem CX_CHAN_MS_TO_PRIME_TUPLE_COUNT (h : CX_CHAN_MS) :
    PrimeTupleAsymptotic :=
  HARDY_LITTLEWOOD_FIXED_SHIFT_TO_PRIME_TUPLE_COUNT (CX_CHAN_MS_TO_WEIGHTED h)

/-- The single-premise conditional endpoint, in both project formulations. -/
theorem HARDY_LITTLEWOOD_OF_CX_CHAN_MS (h : CX_CHAN_MS) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  ⟨CX_CHAN_MS_TO_WEIGHTED h, CX_CHAN_MS_TO_PRIME_TUPLE_COUNT h⟩

#print axioms HARDY_LITTLEWOOD_OF_CX_CHAN_MS

end MasterPackage.HardyLittlewood
