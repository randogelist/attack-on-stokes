import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairMixingSchur_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
One explicit pair-complexity witness: exact collision multiplicity plus an
absolute off-diagonal Schur-row bound.
-/
structure PairComplexityWitness (Y shell : ℕ) where
  schur : ℝ
  schurBound : NonzeroSchurRowBoundAt Y shell schur

noncomputable def PairComplexityWitness.value
    {Y shell : ℕ} (W : PairComplexityWitness Y shell) : ℝ :=
  (upperFourthCollisionMultiplicity Y shell : ℝ) + W.schur

theorem PairComplexityWitness.value_nonneg
    {Y shell : ℕ} (W : PairComplexityWitness Y shell) :
    0 ≤ W.value := by
  unfold PairComplexityWitness.value
  exact add_nonneg (by positivity) W.schurBound.1

/--
Conditional finite algebra theorem: a Schur quadratic bound plus the proved
collision-multiplicity estimate controls the full centered pair energy.
-/
theorem centeredPairEnergy_le_pairComplexity_of_schur
    (hSchur : NonzeroMixingSchurBound)
    (Y shell : ℕ) (W : PairComplexityWitness Y shell) :
    upperFourthCenteredPairSumEnergy Y shell ≤
      W.value * (upperFourthPairCoefficientSquareMass Y shell) ^ 2 := by
  have hExact :=
    upperFourthExactPairCollisionEnergy_le_multiplicity_mul Y shell
  have hMixAbs :=
    hSchur Y shell W.schur W.schurBound
  have hMix :
      upperFourthNonzeroPairMixingEnergy Y shell ≤
        W.schur * (upperFourthPairCoefficientSquareMass Y shell) ^ 2 :=
    (le_abs_self _).trans hMixAbs
  have hWick : 0 ≤ upperFourthPairSumWickUpper Y shell := by
    unfold upperFourthPairSumWickUpper
    positivity
  rw [upperFourthCenteredPairSumEnergy_eq_excess_add_mixing]
  unfold upperFourthExactCollisionExcess PairComplexityWitness.value
  calc
    upperFourthExactPairCollisionEnergy Y shell -
          upperFourthPairSumWickUpper Y shell +
        upperFourthNonzeroPairMixingEnergy Y shell
      ≤ upperFourthExactPairCollisionEnergy Y shell +
          upperFourthNonzeroPairMixingEnergy Y shell := by
            linarith
    _ ≤
        (upperFourthCollisionMultiplicity Y shell : ℝ) *
            (upperFourthPairCoefficientSquareMass Y shell) ^ 2 +
          W.schur *
            (upperFourthPairCoefficientSquareMass Y shell) ^ 2 :=
      add_le_add hExact hMix
    _ = _ := by ring

/--
Finite algebra target: combined pair complexity controls centered energy.
-/
def PairComplexityControlsCenteredEnergy : Prop :=
  NonzeroMixingSchurBound ∧
  ∀ Y shell : ℕ, ∀ W : PairComplexityWitness Y shell,
    upperFourthCenteredPairSumEnergy Y shell ≤
      W.value * (upperFourthPairCoefficientSquareMass Y shell) ^ 2

/--
Single sign-free structured upper donor. For every active shell, choose one
Schur-row witness so that collision multiplicity plus Schur mass has a fixed
power saving over linear growth.
-/
def CriticalHighShellPairComplexityPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∃ W : PairComplexityWitness Y shell,
        W.value ≤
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
