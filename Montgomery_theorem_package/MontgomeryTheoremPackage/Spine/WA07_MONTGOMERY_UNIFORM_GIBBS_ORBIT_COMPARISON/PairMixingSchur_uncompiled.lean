import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairCollisionMultiplicity_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Absolute off-diagonal kernel row mass for one ordered pair. -/
noncomputable def upperFourthNonzeroKernelRowMass
    (Y shell : ℕ) (P : UpperFourthPair Y shell) : ℝ :=
  ∑ Q : UpperFourthPair Y shell,
    if upperFourthPairFrequency Y shell P =
        upperFourthPairFrequency Y shell Q then
      0
    else
      |(upperFourthCellKernel Y
        (upperFourthPairFrequency Y shell P -
          upperFourthPairFrequency Y shell Q)).re|

theorem upperFourthNonzeroKernelRowMass_nonneg
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    0 ≤ upperFourthNonzeroKernelRowMass Y shell P := by
  unfold upperFourthNonzeroKernelRowMass
  positivity

/--
An explicit nonnegative Schur-row bound witness. This avoids introducing a
maximum over a possibly empty real-valued finite family.
-/
def NonzeroSchurRowBoundAt (Y shell : ℕ) (L : ℝ) : Prop :=
  0 ≤ L ∧
    ∀ P : UpperFourthPair Y shell,
      upperFourthNonzeroKernelRowMass Y shell P ≤ L

/--
Finite Schur estimate target. If every absolute off-diagonal row is bounded
by L, then the signed quadratic mixing form is bounded by L times the pair
coefficient square mass.
-/
def NonzeroMixingSchurBound : Prop :=
  ∀ Y shell : ℕ, ∀ L : ℝ,
    NonzeroSchurRowBoundAt Y shell L →
    |upperFourthNonzeroPairMixingEnergy Y shell| ≤
      L * (upperFourthPairCoefficientSquareMass Y shell) ^ 2

/--
Unsigned Schur-row power-saving donor. The bound value is carried explicitly
for each shell.
-/
def CriticalHighShellNonzeroSchurPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      NonzeroSchurRowBoundAt Y shell
        (C * Real.rpow (1 + upperShellHeight Y shell) (1 - δ))

/--
Theoremic bridge target from the sign-free Schur donor to nonzero-mixing
Dini, using the classical square-mass estimate and dyadic geometric summation.
-/
def NonzeroSchurPowerSavingToMixingDini : Prop :=
  NonzeroMixingSchurBound →
  CriticalHighShellSquareMassLaw →
  CriticalHighShellNonzeroSchurPowerSaving →
    CriticalHighShellNonzeroMixingDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
