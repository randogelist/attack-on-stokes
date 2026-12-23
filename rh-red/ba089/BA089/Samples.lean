import BA089.Arithmetic
import RHRedWeakPNT.M40.Exchange

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace GPArithmetic.M40.BridgeDraft
open GPArithmetic.M149 GPArithmetic.M40.RR

theorem level_samples (hg : DirichletLZerosOnLine) : LevelSamples := by
  intro q inst hq r
  rw [← sum_response q hq r]
  exact strip_response hg q hq (shift r) (by unfold shift; omega)

theorem mass_of_grh (hg : DirichletLZerosOnLine) : HadamardIdentity :=
  hadamard_of_samples (level_samples hg)

#print axioms level_samples
#print axioms mass_of_grh

end GPArithmetic.M40.BridgeDraft
end
