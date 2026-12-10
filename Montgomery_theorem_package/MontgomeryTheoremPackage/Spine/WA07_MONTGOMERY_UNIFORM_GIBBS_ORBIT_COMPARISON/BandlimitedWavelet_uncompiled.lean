import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Normalized centered cubic B-spline profile.

This is the standard compactly supported cubic spline normalized to value one
at zero.  It is the frequency-side profile associated, after scaling, with a
nonnegative quartic-sinc time kernel.
-/
def cubicBSplineProfile (x : ℝ) : ℝ :=
  let r := |x|
  if r ≤ 1 then
    1 - (3 / 2 : ℝ) * r ^ 2 + (3 / 4 : ℝ) * r ^ 3
  else if r ≤ 2 then
    (1 / 4 : ℝ) * (2 - r) ^ 3
  else
    0

/-- Support-normalized multiplier: support is contained in [-1,1]. -/
def upperBandlimitedMultiplier (v : ℝ) : ℝ :=
  cubicBSplineProfile (2 * v)

@[simp] theorem upperBandlimitedMultiplier_zero :
    upperBandlimitedMultiplier 0 = 1 := by
  simp [upperBandlimitedMultiplier, cubicBSplineProfile]

theorem upperBandlimitedMultiplier_eq_zero_of_one_le_abs
    {v : ℝ} (hv : 1 ≤ |v|) :
    upperBandlimitedMultiplier v = 0 := by
  unfold upperBandlimitedMultiplier cubicBSplineProfile
  have h2 : 2 ≤ |2 * v| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  by_cases hEq : |2 * v| = 2
  · have hnot1 : ¬ |2 * v| ≤ 1 := by linarith
    simp [hnot1, hEq]
  · have hgt : 2 < |2 * v| := lt_of_le_of_ne h2 (Ne.symm hEq)
    have hnot1 : ¬ |2 * v| ≤ 1 := by linarith
    have hnot2 : ¬ |2 * v| ≤ 2 := by linarith
    simp [hnot1, hnot2]

/--
Frequency wavelet multiplier m(v/2)-m(v).  It is supported in |v|<2 and
vanishes quadratically at v=0.
-/
def upperBandlimitedWaveletMultiplier (v : ℝ) : ℝ :=
  upperBandlimitedMultiplier (v / 2) - upperBandlimitedMultiplier v

/-- Local square-root terminal height from Li_105. -/
def upperFourthTerminalHeight (Y : ℕ) : ℝ :=
  Real.exp (upperBlockY Y / 2) * (upperBlockY Y) ^ 2

/-- The fixed-fourth route is needed only below the local terminal height. -/
def upperFourthActive (Y shell : ℕ) : Prop :=
  upperShellHeight Y shell < upperFourthTerminalHeight Y

/--
Actual bandlimited wavelet packet D_h=Z_(2h)-Z_h, in the reciprocal-ordinate
sine normal form used by the local upper receiver.
-/
noncomputable def upperFourthWaveletPacket
    (Y shell : ℕ) : FinitePhasePacket :=
  let h := upperShellHeight Y shell
  zetaSinePacketUpToHeight (2 * h) fun γ =>
    -2 * upperBandlimitedWaveletMultiplier (γ / h) / γ

/-- Squared coefficient mass of the canonical fixed-fourth wavelet packet. -/
def upperFourthCoefficientSquareMass (Y shell : ℕ) : ℝ :=
  ∑ i : Fin (upperFourthWaveletPacket Y shell).n,
    ((upperFourthWaveletPacket Y shell).coefficient i).sine ^ 2

/--
Finite analytic profile package to formalize.

All fields are elementary consequences of the explicit cubic spline formula;
the final time-kernel realization is the quartic-sinc Fourier identity.
-/
structure BandlimitedWaveletProfileFacts : Prop where
  multiplier_nonneg :
    ∀ v : ℝ, 0 ≤ upperBandlimitedMultiplier v
  multiplier_le_one :
    ∀ v : ℝ, upperBandlimitedMultiplier v ≤ 1
  wavelet_quadratic :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℝ, |v| ≤ 1 →
        |upperBandlimitedWaveletMultiplier v| ≤ C * v ^ 2
  wavelet_support :
    ∀ v : ℝ, 2 ≤ |v| →
      upperBandlimitedWaveletMultiplier v = 0

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
