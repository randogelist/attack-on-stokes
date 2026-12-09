import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Critical integer moment order for one high-zero shell. -/
def upperMomentOrder (Y shell : ℕ) : ℕ :=
  Nat.ceil (4 * upperPressureScale Y shell)

/-- One unsigned shell packet; even absolute moments control both signs. -/
noncomputable def upperMomentPacket (Y shell : ℕ) : FinitePhasePacket :=
  upperShellPacket Y shell false

/-- Actual block-averaged even absolute moment of one shell. -/
noncomputable def upperShellEvenMoment (Y shell : ℕ) : ℝ :=
  let B := upperBlockY Y
  let k := upperMomentOrder Y shell
  ⨍ t in (B - 2)..(2 * B + 2),
    |(upperMomentPacket Y shell).signal t| ^ (2 * k)

/-- Gaussian variance target used by the multiscale receiver. -/
def upperMomentVarianceTarget (Y shell : ℕ) : ℝ :=
  upperVarianceProxy Y shell

/-- Small allowance for the terminal highest shells. -/
def upperMomentTerminalAllowance (Y : ℕ) : ℝ :=
  ((upperBlockY Y) ^ 4)⁻¹

/--
Critical signed-correlation/moment subgoal for the upper Montgomery sector.

This is an INTERNAL WA07 proof target, not a second capstone assumption.
-/
def CriticalHighShellMomentLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperShellActive Y shell →
      upperShellEvenMoment Y shell ≤
        (C *
          ((upperMomentOrder Y shell : ℝ) *
              upperMomentVarianceTarget Y shell +
            upperMomentTerminalAllowance Y)) ^
          (upperMomentOrder Y shell)

/--
The high-shell law is sign-free because |Z|^(2k) is unchanged when the packet
is multiplied by -1.
-/
theorem upperShellPacket_signal_abs_sign_independent
    (Y shell : ℕ) (negative : Bool) (t : ℝ) :
    |(upperShellPacket Y shell negative).signal t| =
      |(upperMomentPacket Y shell).signal t| := by
  cases negative <;>
    simp [upperMomentPacket, upperShellPacket, signFlip,
      zetaSinePacketUpToHeight, FinitePhasePacket.signal]

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
