import OddZetaConditional.Zeta3Native.ArithmeticInput
import OddZetaConditional.Donors.SharpAHVRPNT

/-!
# Legacy full-AHVR arithmetic selector

The literal definitions are shared with the definition-only native receiver
module. This compatibility entry retains its original standing raw-estimate
axiom and sharp donor visibility for existing consumers.

The selected Zeta3Native proof imports ArithmeticInput directly and therefore
does not import this legacy axiom or the sharp-reconstruction donor.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3Framework.NativeArithmetic

/-- Legacy selected output of the historical full-AHVR conditional component.
The historical provider application remains separate from this assumption. -/
axiom principalRawCharacterEstimate :
  RawCharacterEstimate (1 : DirichletCharacter ℂ 1)

end AttackOnZeta.Zeta3Framework.NativeArithmetic

