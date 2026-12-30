import BUGEAUD_DURAND.RemainderTarget
import BUGEAUD_DURAND.RelativeProfileSchedule

/-! B-tier reduction of the exact remote endpoint to two explicitly
open arithmetic discrepancy properties. This is not an unconditional
proof and must never be reported as a solved remote problem. -/
namespace BugeaudDurand.DiscrepancyReduction

open BugeaudDurand.UpperCost BugeaudDurand.RemainderTarget
open BugeaudDurand.RelativeProfileSchedule

theorem BD_REMOTE_DISCREPANCY_REDUCTION
    (A : GlobalRemainderArithmetic) (B : RelativeProfileArithmetic) :
    BugeaudDurand.RemoteEndpoint :=
  BD_REMOTE_CONDITIONAL (BD_upper_counts_of_remainder A)
    (BD_external_occupancy_of_relative_profiles B)

#print axioms BD_REMOTE_DISCREPANCY_REDUCTION

end BugeaudDurand.DiscrepancyReduction
