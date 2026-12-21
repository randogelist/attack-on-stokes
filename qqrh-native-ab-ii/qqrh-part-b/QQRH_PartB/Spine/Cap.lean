import RHRed.LocalCap
import AngularMaster.ZeroGeometry

/-! Reflection from the existing all-scale cap, independent of the integer score. -/

set_option autoImplicit false
namespace RHNative

def ZetaZeroFreeRightStrip : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

theorem riemannHypothesis_of_zeroFreeRightStrip
    (h : ZetaZeroFreeRightStrip) : _root_.RiemannHypothesis := by
  apply AngularMaster.native_RH_iff_xi_zeros_critical.mpr
  apply AngularMaster.xiZerosCritical_of_strip_half
  intro z _ h1 hz
  exact le_of_not_gt fun hhalf => h z hhalf h1 hz

end RHNative

namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box

/-- An independent route to the RH side of the frozen equivalence.
    The same project estimate bounds every finite scale. For a fixed
    right-hand zero choose a single scale exceeding its permitted cap. -/
theorem reflectCap : _root_.RiemannHypothesis := by
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro z hhalf hone hzeta
  exact (not_lt_of_ge (re_le_half_of_strip_zero (z := z) (by linarith) hone hzeta)) hhalf

end QQRHPrimeRootArithmetic.PartB
