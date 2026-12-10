import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthCorrelation_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellTupleFrontier_uncompiled
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Ordered pairs of actual high-shell zero coordinates. -/
abbrev UpperPair (Y shell : ℕ) := UpperTuple Y shell 2

/-- Positive pair coefficient. -/
def upperPairWeight (Y shell : ℕ) (P : UpperPair Y shell) : ℝ :=
  upperTupleWeight Y shell 2 P

/-- Pair-sum ordinate. -/
def upperPairFrequency (Y shell : ℕ) (P : UpperPair Y shell) : ℝ :=
  upperTupleFrequency Y shell 2 P

/-- Fourier kernel on the fixed local fourth-moment cell. -/
def upperFourthCellKernel (Y : ℕ) (ω : ℝ) : ℂ :=
  let B := upperBlockY Y
  ⨍ t in (B - 2)..(B + 2),
    Complex.exp (Complex.I * (ω * t))

/--
Literal signed pair-sum Gram energy.  This retains the block-center phase and
therefore does not replace the kernel by its absolute value.
-/
def upperPairSumGramEnergy (Y shell : ℕ) : ℝ :=
  ∑ P : UpperPair Y shell,
    ∑ Q : UpperPair Y shell,
      upperPairWeight Y shell P *
        upperPairWeight Y shell Q *
        (upperFourthCellKernel Y
          (upperPairFrequency Y shell P -
            upperPairFrequency Y shell Q)).re

/--
A safe complex-Wick upper model for the pair-sum packet.  The factor two is
the ordered-pair permutation bound; the real sine fourth model used downstream
is sharper and is kept separate.
-/
def upperPairSumWickUpper (Y shell : ℕ) : ℝ :=
  2 * (upperCoefficientSquareMass Y shell) ^ 2

/-- Signed centered pair-sum energy. Negative values are favorable. -/
def upperCenteredPairSumEnergy (Y shell : ℕ) : ℝ :=
  upperPairSumGramEnergy Y shell - upperPairSumWickUpper Y shell

/--
Zero-side signed pair-sum logarithmic saving.

This is a candidate donor normal form for the active connected-fourth leaf.
The exact bridge to the real sine fourth cumulant is deliberately separated
below as a finite normalization theorem target.
-/
def CriticalHighShellCenteredPairSumLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperShellActive Y shell →
      upperCenteredPairSumEnergy Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5)

/--
Finite expansion theorem target:
the fourth moment of the positive-frequency complex shell polynomial is the
pair-sum Gram energy on the same local cell.
-/
def HighShellPairSumExpansionIdentity : Prop :=
  ∀ Y shell : ℕ,
    let B := upperBlockY Y
    (⨍ t in (B - 2)..(B + 2),
      ‖upperComplexShellSignal Y shell t‖ ^ 4)
      =
    upperPairSumGramEnergy Y shell

/--
Finite normalization theorem target from the complex pair-sum energy to the
real-sine connected fourth error used by WA07-H4.

No research content should remain here once the finite trigonometric
expansion and diagonal pairings are normalized.
-/
def PairSumToRealFourthConnectedBridge : Prop :=
  CriticalHighShellCenteredPairSumLaw →
    CriticalHighShellFourthConnectedLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
