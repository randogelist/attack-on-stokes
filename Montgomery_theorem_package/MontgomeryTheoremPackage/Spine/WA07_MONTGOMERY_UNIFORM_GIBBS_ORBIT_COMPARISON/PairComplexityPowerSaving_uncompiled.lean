import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairMixingSchur_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Combined exact-collision and off-diagonal Schur complexity. -/
noncomputable def upperFourthPairComplexity (Y shell : ℕ) : ℝ :=
  (upperFourthCollisionMultiplicity Y shell : ℝ) +
    upperFourthNonzeroSchurRow Y shell

/-- Finite algebra target: combined pair complexity controls centered energy. -/
def PairComplexityControlsCenteredEnergy : Prop :=
  NonzeroMixingSchurBound ∧
  ∀ Y shell : ℕ,
    upperFourthCenteredPairSumEnergy Y shell ≤
      upperFourthPairComplexity Y shell *
        (upperFourthPairCoefficientSquareMass Y shell) ^ 2

/--
Single sign-free structured upper donor: any fixed power saving over linear
growth of the combined pair complexity.
-/
def CriticalHighShellPairComplexityPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthPairComplexity Y shell ≤
        C * Real.rpow (1 + upperShellHeight Y shell) (1 - δ)

/-- Theoremic asymptotic bridge target. -/
def PairComplexityPowerSavingToExactPairDini : Prop :=
  PairComplexityControlsCenteredEnergy →
  CriticalHighShellSquareMassLaw →
  CriticalHighShellPairComplexityPowerSaving →
    CriticalHighShellExactPairDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
