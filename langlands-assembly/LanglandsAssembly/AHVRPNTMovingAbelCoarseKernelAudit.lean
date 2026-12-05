import LanglandsAssembly.AHVRPNTMovingAbelCoarseKernel

set_option autoImplicit false
noncomputable section

open Filter

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelCoarseKernelAudit

open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelNumerics
open AHVRPNTMovingAbelCoarseKernel

/-!
# Coarse moving-Abel kernel audit

The factor 2^epsilon is a theoremically harmless floor-to-continuous loss.
No coarse arithmetic control is selected here.
-/

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      width X < ε ∧
      coarseAbelCoefficient ε X ≤ (1 : ℝ) / 3 :=
  eventually_coarseAbelCoefficient_le_one_third ε hε

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (R : CoarseRawMovingAbelControl χ) :
    MovingAbelControl χ :=
  movingAbelControlOfCoarseRaw χ R

example :
    CoarseRawMovingAbelTarget →
      AHVRPNTOnlyAxiomAssembly.MovingAbelTarget :=
  MOVING_ABEL_TARGET_OF_COARSE_RAW

#print axioms LanglandsAssembly.AHVRPNTMovingAbelCoarseKernel.eventually_coarseAbelCoefficient_le_one_third
#print axioms LanglandsAssembly.AHVRPNTMovingAbelCoarseKernel.movingAbelControlOfCoarseRaw
#print axioms LanglandsAssembly.AHVRPNTMovingAbelCoarseKernel.MOVING_ABEL_TARGET_OF_COARSE_RAW

end AHVRPNTMovingAbelCoarseKernelAudit
end LanglandsAssembly
