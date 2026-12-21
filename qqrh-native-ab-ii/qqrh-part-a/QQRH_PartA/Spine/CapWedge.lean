import RHRed.LocalCap
import RHMaster.QQRHClosure

/-!
Project route to all slopes before applying the cofinal criterion.
The source is RHRed.Box.cap, which already excludes right-hand zeros
when used at a suitable scale. This file does not use Part B or CX_this.
-/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA
open RHRed.Box

/-- Reflection supplies the other half of the bound for a strip zero. -/
theorem allSlopes_of_project_cap : RHMaster.AllSlopeQQRH :=
  RHMaster.allSlopeQQRH_of_xiZerosCritical
    (AngularMaster.xiZerosCritical_of_strip_half fun z => re_le_half_of_strip_zero (z := z))

theorem cofinal_of_project_cap : RHMaster.CofinalSlopeQQRH :=
  RHMaster.cofinalSlopeQQRH_of_all allSlopes_of_project_cap

end QQRHPrimeRootArithmetic.PartA
