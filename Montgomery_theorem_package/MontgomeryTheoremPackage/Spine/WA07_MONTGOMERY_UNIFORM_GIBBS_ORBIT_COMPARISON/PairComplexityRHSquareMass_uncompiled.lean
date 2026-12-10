import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairComplexityLogSaving_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.RHPairCorrelationSquareMass_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Protected log-log weight for the exact fixed-power borderline. -/
def upperFourthLogLogWeight (Y shell : ℕ) : ℝ :=
  1 + |Real.log (upperFourthLogWeight Y shell)|

theorem upperFourthLogLogWeight_one_le (Y shell : ℕ) :
    1 ≤ upperFourthLogLogWeight Y shell := by
  unfold upperFourthLogLogWeight
  linarith [abs_nonneg (Real.log (upperFourthLogWeight Y shell))]

/--
RH-pair-correlation optimized clean logarithmic pair-complexity donor.

Because V_h << log(h)/h, a reserve above six logarithmic powers is enough.
-/
def CriticalHighShellPairComplexityRHLogSaving : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∃ W : PairComplexityWitness Y shell,
        W.value ≤
          C * (1 + upperShellHeight Y shell) /
            Real.rpow (upperFourthLogWeight Y shell) (6 + η)

/--
Exact fixed-log borderline representative.

At six logarithmic powers one needs four log-log powers in the pair
complexity denominator; the resulting shell cost is 1/(log h log log h).
-/
def CriticalHighShellPairComplexityRHBorderline : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∃ W : PairComplexityWitness Y shell,
        W.value ≤
          C * (1 + upperShellHeight Y shell) /
            ((upperFourthLogWeight Y shell) ^ 6 *
              (upperFourthLogLogWeight Y shell) ^ 4)

/-- Theoremic bridge target for the clean 6+eta law. -/
def PairComplexityRHLogSavingToExactPairDini : Prop :=
  PairComplexityControlsCenteredEnergy →
  CriticalHighShellRHPairCorrelationSquareMassLaw →
  CriticalHighShellPairComplexityRHLogSaving →
    CriticalHighShellExactPairDiniLaw

/-- Theoremic bridge target for the exact log^6 loglog^4 borderline. -/
def PairComplexityRHBorderlineToExactPairDini : Prop :=
  PairComplexityControlsCenteredEnergy →
  CriticalHighShellRHPairCorrelationSquareMassLaw →
  CriticalHighShellPairComplexityRHBorderline →
    CriticalHighShellExactPairDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
