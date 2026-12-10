import MontgomeryTheoremPackage.Spine.WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualRHBridge_uncompiled
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Canonical ordinary low-zero cutoff at prime scale x. -/
def actualLowZeroHeight (x : ℝ) : ℝ :=
  max 2 (Real.log (Real.log x))

/-- The sharp Montgomery denominator after the sqrt(x) factor is removed. -/
def actualTripleLogSquare (x : ℝ) : ℝ :=
  (Real.log (Real.log (Real.log x))) ^ 2

/-- Actual multiplicity-weighted low-zero sine numerator in logarithmic time. -/
def actualLowZeroSineNumerator (x : ℝ) : ℝ :=
  -2 * ∑ s : ZetaCriticalZeroUpToHeight (actualLowZeroHeight x),
    (analyticOrderNatAt riemannZeta s.1 : ℝ) *
      Real.sin (s.1.im * Real.log x) / s.1.im

/-- Literal normalized low-zero block used in the actual WA04 adapter. -/
def actualLowZeroBlock (x : ℝ) : ℝ :=
  actualLowZeroSineNumerator x / actualTripleLogSquare x

/-- Literal reciprocal-mass amplitude envelope for the low-zero block. -/
def actualLowZeroAmplitude (x : ℝ) : ℝ :=
  criticalReciprocalMass (actualLowZeroHeight x) /
    actualTripleLogSquare x

/-- Finite triangle-inequality bound for the literal low-zero block. -/
def ActualLowZeroBlockBound : Prop :=
  ∀ x : ℝ,
    -actualLowZeroAmplitude x ≤ actualLowZeroBlock x ∧
      actualLowZeroBlock x ≤ actualLowZeroAmplitude x

/--
Classical reciprocal-zero mass asymptotics imply the amplitude approaches the
sharp upper constant from within every positive error.
-/
def ActualLowZeroAmplitudeUpper : Prop :=
  EventuallyLEAtTop actualLowZeroAmplitude montgomeryConstant

/--
The entire upper research content after the low-zero block is fixed:
the actual normalized prime error is uniformly asymptotic to the literal
low-zero block.
-/
def ActualLowZeroTailClose : Prop :=
  WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.EventuallyCloseAtTop
    (normalizedPrimeError actualPrimeCountingProfile)
    actualLowZeroBlock

/--
Literal construction of WA04 for the actual Chebyshev profile.

The research/provider burden is only ActualLowZeroTailClose.  The block bound
is finite algebra and the amplitude upper law is classical zero counting.
-/
theorem actualLowZeroData_to_WA04
    (hBound : ActualLowZeroBlockBound)
    (hAmp : ActualLowZeroAmplitudeUpper)
    (hTail : ActualLowZeroTailClose) :
    WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds
      actualPrimeCountingProfile where
  block := actualLowZeroBlock
  amplitude := actualLowZeroAmplitude
  block_bounded := hBound
  amplitude_upper := hAmp
  tail_close := hTail

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
