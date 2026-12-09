import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellMoment_uncompiled
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
noncomputable section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Positive exponential weight associated with one actual shell coordinate. -/
def upperExponentialWeight
    (Y shell : ℕ) (i : Fin (upperMomentPacket Y shell).n) : ℝ :=
  |((upperMomentPacket Y shell).coefficient i).sine|

/-- Complex positive-frequency shell polynomial. -/
def upperComplexShellSignal (Y shell : ℕ) (t : ℝ) : ℂ :=
  ∑ i : Fin (upperMomentPacket Y shell).n,
    (upperExponentialWeight Y shell i : ℂ) *
      Complex.exp (Complex.I *
        ((upperMomentPacket Y shell).frequency i * t))

/-- Ordered k-tuples of shell coordinates. -/
abbrev UpperTuple (Y shell k : ℕ) :=
  Fin k → Fin (upperMomentPacket Y shell).n

/-- Product coefficient of one ordered tuple. -/
def upperTupleWeight
    (Y shell k : ℕ) (G : UpperTuple Y shell k) : ℝ :=
  ∏ r : Fin k, upperExponentialWeight Y shell (G r)

/-- Sum of ordinates in one ordered tuple. -/
def upperTupleFrequency
    (Y shell k : ℕ) (G : UpperTuple Y shell k) : ℝ :=
  ∑ r : Fin k, (upperMomentPacket Y shell).frequency (G r)

/-- Multiplicity with which a coordinate occurs in an ordered tuple. -/
def upperTupleMultiplicity
    {Y shell k : ℕ} (G : UpperTuple Y shell k)
    (i : Fin (upperMomentPacket Y shell).n) : ℕ :=
  (Finset.univ.filter fun r : Fin k => G r = i).card

/-- Same multiset of coordinates, possibly in a different order. -/
def UpperTuplesMatched
    {Y shell k : ℕ} (G H : UpperTuple Y shell k) : Prop :=
  ∀ i : Fin (upperMomentPacket Y shell).n,
    upperTupleMultiplicity G i = upperTupleMultiplicity H i

/-- Normalized Fourier kernel of the enlarged shell block. -/
def upperBlockFourierKernel (Y : ℕ) (ω : ℝ) : ℂ :=
  let B := upperBlockY Y
  ⨍ t in (B - 2)..(2 * B + 2),
    Complex.exp (Complex.I * (ω * t))

/--
Matched-multiset contribution. For matched tuples the frequency difference is
exactly zero, so the normalized time kernel is one.
-/
def upperMatchedTupleContribution (Y shell k : ℕ) : ℝ :=
  ∑ G : UpperTuple Y shell k,
    ∑ H : UpperTuple Y shell k,
      if UpperTuplesMatched G H then
        upperTupleWeight Y shell k G * upperTupleWeight Y shell k H
      else 0

/--
Real signed contribution of all non-matching ordered tuple pairs. This is the
literal growing near-relation cloud that remains after the Gaussian matched
part is removed.
-/
def upperOffDiagonalSignedContribution
    (Y shell k : ℕ) : ℝ :=
  ∑ G : UpperTuple Y shell k,
    ∑ H : UpperTuple Y shell k,
      if UpperTuplesMatched G H then 0 else
        upperTupleWeight Y shell k G *
          upperTupleWeight Y shell k H *
          (upperBlockFourierKernel Y
            (upperTupleFrequency Y shell k G -
              upperTupleFrequency Y shell k H)).re

/-- Squared l2 coefficient mass of one shell exponential polynomial. -/
def upperCoefficientSquareMass (Y shell : ℕ) : ℝ :=
  ∑ i : Fin (upperMomentPacket Y shell).n,
    (upperExponentialWeight Y shell i) ^ 2

/--
Finite combinatorial target: matched tuples have the standard Gaussian
permutation bound. This is theoremic finite algebra once the definitions are
expanded; it is not the research input.
-/
def MatchedTupleGaussianBound : Prop :=
  ∀ Y shell k : ℕ,
    upperMatchedTupleContribution Y shell k ≤
      (Nat.factorial k : ℝ) *
        (upperCoefficientSquareMass Y shell) ^ k

/--
The one remaining high-shell research law after matched multisets are removed.

Only an UPPER bound is requested because negative off-diagonal cancellation is
favorable. The moment order is the canonical growing logarithmic order.
-/
def CriticalHighShellOffDiagonalLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperShellActive Y shell →
      let k := upperMomentOrder Y shell
      upperOffDiagonalSignedContribution Y shell k ≤
        (C *
          ((k : ℝ) * upperMomentVarianceTarget Y shell +
            upperMomentTerminalAllowance Y)) ^ k

/--
Exact finite expansion target for the positive-frequency complex moment.
Proving this is algebra/integration of a finite sum, not a number-theoretic
hypothesis.
-/
def HighShellTupleExpansionIdentity : Prop :=
  ∀ Y shell k : ℕ,
    ⨍ t in (upperBlockY Y - 2)..(2 * upperBlockY Y + 2),
        ‖upperComplexShellSignal Y shell t‖ ^ (2 * k)
      =
      upperMatchedTupleContribution Y shell k +
        upperOffDiagonalSignedContribution Y shell k

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
