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

/-- Maximum absolute off-diagonal Schur row mass. -/
noncomputable def upperFourthNonzeroSchurRow
    (Y shell : ℕ) : ℝ :=
  Finset.univ.sup
    (fun P : UpperFourthPair Y shell =>
      upperFourthNonzeroKernelRowMass Y shell P)

theorem upperFourthNonzeroKernelRowMass_nonneg
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    0 ≤ upperFourthNonzeroKernelRowMass Y shell P := by
  unfold upperFourthNonzeroKernelRowMass
  positivity

theorem upperFourthNonzeroKernelRowMass_le_schur
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    upperFourthNonzeroKernelRowMass Y shell P ≤
      upperFourthNonzeroSchurRow Y shell := by
  classical
  unfold upperFourthNonzeroSchurRow
  exact Finset.le_sup
    (s := (Finset.univ : Finset (UpperFourthPair Y shell))) P (by simp)

/--
Finite Schur estimate target.

Because the kernel is symmetric in P,Q, the maximum absolute row sum bounds
the quadratic form by rowMass * sum_P b_P^2. This theorem is finite algebra
and introduces no arithmetic hypothesis.
-/
def NonzeroMixingSchurBound : Prop :=
  ∀ Y shell : ℕ,
    |upperFourthNonzeroPairMixingEnergy Y shell| ≤
      upperFourthNonzeroSchurRow Y shell *
        (upperFourthPairCoefficientSquareMass Y shell) ^ 2

/--
Unsigned Schur-row power-saving donor.

Any fixed positive power saving over linear growth is sufficient, together
with the classical square-mass estimate, to make the nonzero-mixing Dini cost
summable.
-/
def CriticalHighShellNonzeroSchurPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthNonzeroSchurRow Y shell ≤
        C * Real.rpow (1 + upperShellHeight Y shell) (1 - δ)

/--
Bridge target from the sign-free Schur donor to the exact nonzero-mixing
Dini law. The proof uses the classical square-mass estimate and dyadic
geometric summation; no further number-theory input is intended.
-/
def NonzeroSchurPowerSavingToMixingDini : Prop :=
  NonzeroMixingSchurBound →
  CriticalHighShellSquareMassLaw →
  CriticalHighShellNonzeroSchurPowerSaving →
    CriticalHighShellNonzeroMixingDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
