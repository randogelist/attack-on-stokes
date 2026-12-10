import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BandlimitedWavelet_uncompiled
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Fixed fourth absolute moment of the canonical Li_106 bandlimited wavelet
D_h=Z_(2h)-Z_h on the local log-time cell.
-/
noncomputable def upperShellFourthMoment (Y shell : ℕ) : ℝ :=
  let B := upperBlockY Y
  ⨍ t in (B - 2)..(B + 2),
    |(upperFourthWaveletPacket Y shell).signal t| ^ 4

/-- Logarithmic denominator used by the fixed fourth-moment leaf. -/
def upperFourthLogWeight (Y shell : ℕ) : ℝ :=
  1 + |Real.log (2 + upperShellHeight Y shell)|

theorem upperFourthLogWeight_pos (Y shell : ℕ) :
    0 < upperFourthLogWeight Y shell := by
  unfold upperFourthLogWeight
  positivity

/--
Optimized high-shell research law on the actual local-reproduction band.

The research condition stops at the Li_105 square-root terminal height.
Higher zero shells are absorbed by the terminal smoothing/explicit-formula
receiver and are not part of this law.
-/
def CriticalHighShellFourthMomentLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperShellFourthMoment Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5)

/--
Expected deterministic output of local Fourier reproduction from the fixed
fourth-moment law.  This remains a theoremic receiver target.
-/
def CriticalHighShellFourthSupLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∀ t : ℝ,
        upperBlockY Y - 1 ≤ t →
        t ≤ upperBlockY Y + 1 →
        |(upperFourthWaveletPacket Y shell).signal t| ≤
          C / Real.rpow (upperFourthLogWeight Y shell) (5 / 4 : ℝ)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
