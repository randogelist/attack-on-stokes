import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellMoment_uncompiled
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Fixed fourth absolute moment of one canonical smoothed sharp shell. -/
noncomputable def upperShellFourthMoment (Y shell : ℕ) : ℝ :=
  let B := upperBlockY Y
  ⨍ t in (B - 2)..(B + 2),
    |(upperMomentPacket Y shell).signal t| ^ 4

/-- Logarithmic denominator used by the fixed fourth-moment leaf. -/
def upperFourthLogWeight (Y shell : ℕ) : ℝ :=
  1 + |Real.log (2 + upperShellHeight Y shell)|

theorem upperFourthLogWeight_pos (Y shell : ℕ) :
    0 < upperFourthLogWeight Y shell := by
  unfold upperFourthLogWeight
  positivity

/--
Optimized high-shell research law.

The power five is a fixed concrete choice corresponding to p=4 with one full
logarithmic saving.  It is stronger than merely having a fourth moment, but
far weaker than the previous logarithmically growing moment-order law.
-/
def CriticalHighShellFourthMomentLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperShellActive Y shell →
      upperShellFourthMoment Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5)

/--
The fourth-moment leaf is sign-free because the signed shell packets differ
only by an overall minus sign.
-/
theorem upperShellFourthMoment_sign_independent
    (Y shell : ℕ) (negative : Bool) :
    let B := upperBlockY Y
    (⨍ t in (B - 2)..(B + 2),
      |(upperShellPacket Y shell negative).signal t| ^ 4)
      =
    upperShellFourthMoment Y shell := by
  dsimp [upperShellFourthMoment]
  apply intervalAverage_congr_codiscreteWithin
  exact Filter.EventuallyEq.of_forall fun t => by
    rw [upperShellPacket_signal_abs_sign_independent]
    rfl

/--
Expected deterministic output of local Fourier reproduction from the fixed
fourth-moment law.  This is kept as an explicit theorem target rather than
folded into the research law.
-/
def CriticalHighShellFourthSupLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperShellActive Y shell →
      ∀ t : ℝ,
        upperBlockY Y - 1 ≤ t →
        t ≤ upperBlockY Y + 1 →
        |(upperMomentPacket Y shell).signal t| ≤
          C / Real.rpow (upperFourthLogWeight Y shell) (5 / 4 : ℝ)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
