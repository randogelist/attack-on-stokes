import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceTolerancePowerCore_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCore_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Elementary eventual comparison between a fixed positive power loss and the
thin logarithmic face core.

For every fixed delta>0, T^(1-delta) is eventually below T/(log T)^3.
-/
def FacePowerCoreEventuallyInsideThinCore : Prop :=
  ∀ δ : ℝ, FacePowerCoreSlack δ →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      facePowerCoreHeight δ H ≤ faceCoreHeight H

/--
Real-variable asymptotic input behind the inclusion.

This is a direct consequence of log(x)^3=o(x^delta).
-/
def LogCubeEventuallyBelowPower : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ 3 ≤ Real.rpow x δ

/-- Mathlib's standard log-versus-power little-o theorem supplies the input. -/
theorem logCubeEventuallyBelowPower : LogCubeEventuallyBelowPower := by
  intro δ hδ
  have hsmall :
      (fun x : ℝ => Real.log x ^ (3 : ℝ)) =o[atTop]
        (fun x : ℝ => x ^ δ) :=
    Real.isLittleO_log_rpow_rpow_atTop (3 : ℝ) hδ
  have hbound := hsmall.bound zero_lt_one
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hxpow0 : 0 ≤ x ^ δ := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlog0 _),
    abs_of_nonneg hxpow0, one_mul] at hx
  simpa [Real.rpow_natCast] using hx

/--
Port target from the real-variable comparison to the literal natural-height
WA07 core schedule.  This step is only composition with H |-> H+2 and
algebraic rewriting of real powers.
-/
def LogCubePowerToFaceCoreInclusion : Prop :=
  LogCubeEventuallyBelowPower → FacePowerCoreEventuallyInsideThinCore

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
