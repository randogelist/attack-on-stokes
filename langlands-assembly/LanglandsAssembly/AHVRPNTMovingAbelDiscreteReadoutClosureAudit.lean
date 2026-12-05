import LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelDiscreteReadoutClosureAudit

open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelDiscreteReadoutClosure

/-!
# Native moving-Abel closure audit

The discrete norm readout, moving-Abel control, and family-wide moving-Abel
target are all theorem-constructed from the literal corrected prime sums and
the previously constructed L1 identities. No selected moving-Abel axiom is
introduced here.
-/

example {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DiscreteAbelNormReadout χ :=
  nativeDiscreteAbelNormReadout χ

example {q : ℕ} (χ : DirichletCharacter ℂ q) :
    MovingAbelControl χ :=
  MOVING_ABEL_CONTROL_NATIVE χ

example :
    AHVRPNTOnlyAxiomAssembly.MovingAbelTarget :=
  MOVING_ABEL_TARGET_NATIVE

#print axioms LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure.nativeDiscreteAbelNormReadout
#print axioms LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure.MOVING_ABEL_CONTROL_NATIVE
#print axioms LanglandsAssembly.AHVRPNTMovingAbelDiscreteReadoutClosure.MOVING_ABEL_TARGET_NATIVE
#print axioms LanglandsAssembly.AHVRPNTMovingAbelUniformBase.COMPLETION_CORRECTION_COMPACT_BOUND
#print axioms LanglandsAssembly.AHVRPNTMovingAbelUniformBase.MOVING_PRINCIPAL_ERROR_BLOCK_BOUND

end AHVRPNTMovingAbelDiscreteReadoutClosureAudit
end LanglandsAssembly
