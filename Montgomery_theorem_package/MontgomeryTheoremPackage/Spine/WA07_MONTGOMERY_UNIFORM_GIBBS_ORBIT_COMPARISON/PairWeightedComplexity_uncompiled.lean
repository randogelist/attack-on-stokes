import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairMixingSchur_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.RHPairCorrelationSquareMass_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairComplexityRHSquareMass_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.KernelIdentity_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Total square mass of the ordered-pair coefficients. -/
noncomputable def upperFourthPairWeightSquareTotal (Y shell : ℕ) : ℝ :=
  ∑ P : UpperFourthPair Y shell,
    (upperFourthPairWeight Y shell P) ^ 2

/-- Pair coefficient square mass is exactly V_h^2. -/
theorem upperFourthPairWeightSquareTotal_eq
    (Y shell : ℕ) :
    upperFourthPairWeightSquareTotal Y shell =
      (upperFourthPairCoefficientSquareMass Y shell) ^ 2 := by
  unfold upperFourthPairWeightSquareTotal upperFourthPairWeight
    upperFourthPairCoefficientSquareMass
  rw [← Fintype.sum_prod_type, Fintype.sum_mul_sum]
  simp_rw [mul_pow]
  ring

/--
Coefficient-weighted exact collision complexity.  Unlike the maximum fibre,
this charges a crowded pair-sum class only in proportion to the actual
wavelet coefficient square carried by its members.
-/
noncomputable def upperFourthWeightedCollisionComplexity
    (Y shell : ℕ) : ℝ :=
  ∑ P : UpperFourthPair Y shell,
    (upperFourthPairWeight Y shell P) ^ 2 *
      ((upperFourthPairCollisionFiber Y shell P).card : ℝ)

/-- Coefficient-weighted absolute off-diagonal Schur complexity. -/
noncomputable def upperFourthWeightedSchurComplexity
    (Y shell : ℕ) : ℝ :=
  ∑ P : UpperFourthPair Y shell,
    (upperFourthPairWeight Y shell P) ^ 2 *
      upperFourthNonzeroKernelRowMass Y shell P

/-- Combined coefficient-weighted pair-sum complexity. -/
noncomputable def upperFourthWeightedPairComplexity
    (Y shell : ℕ) : ℝ :=
  upperFourthWeightedCollisionComplexity Y shell +
    upperFourthWeightedSchurComplexity Y shell

theorem upperFourthWeightedPairComplexity_nonneg
    (Y shell : ℕ) :
    0 ≤ upperFourthWeightedPairComplexity Y shell := by
  unfold upperFourthWeightedPairComplexity
    upperFourthWeightedCollisionComplexity
    upperFourthWeightedSchurComplexity
  positivity

/-- Absolute real cell kernel is symmetric under exchanging pair frequencies. -/
theorem upperFourthCellKernel_re_abs_comm
    (Y shell : ℕ) (P Q : UpperFourthPair Y shell) :
    |(upperFourthCellKernel Y
        (upperFourthPairFrequency Y shell P -
          upperFourthPairFrequency Y shell Q)).re|
      =
    |(upperFourthCellKernel Y
        (upperFourthPairFrequency Y shell Q -
          upperFourthPairFrequency Y shell P)).re| := by
  rw [upperFourthCellKernel_re_eq, upperFourthCellKernel_re_eq]
  have hneg :
      upperFourthPairFrequency Y shell Q -
          upperFourthPairFrequency Y shell P =
        -(upperFourthPairFrequency Y shell P -
          upperFourthPairFrequency Y shell Q) := by ring
  rw [hneg, Real.cos_neg, Real.sinc_neg]

/--
Finite weighted collision inequality target.

By 2ab <= a^2+b^2 and symmetry of the exact-collision relation, the exact
collision energy is bounded by the coefficient-weighted fibre cardinality.
-/
def WeightedCollisionEnergyBound : Prop :=
  ∀ Y shell : ℕ,
    upperFourthExactPairCollisionEnergy Y shell ≤
      upperFourthWeightedCollisionComplexity Y shell

/--
Finite weighted Schur inequality target.

The same symmetric 2ab argument bounds the absolute nonzero mixing quadratic
form by the coefficient-weighted absolute kernel row mass.
-/
def WeightedNonzeroMixingBound : Prop :=
  ∀ Y shell : ℕ,
    |upperFourthNonzeroPairMixingEnergy Y shell| ≤
      upperFourthWeightedSchurComplexity Y shell

/-- Combined finite weighted-complexity control of centered pair energy. -/
def WeightedPairComplexityControlsCenteredEnergy : Prop :=
  WeightedCollisionEnergyBound ∧ WeightedNonzeroMixingBound

/--
Normalized weighted-complexity factor at one shell.

Since pairWeightSquareTotal=V_h^2, K is the coefficient-weighted average
collision/Schur complexity seen by the actual wavelet.
-/
def WeightedPairComplexityFactorAt
    (Y shell : ℕ) (K : ℝ) : Prop :=
  0 ≤ K ∧
    upperFourthWeightedPairComplexity Y shell ≤
      K * upperFourthPairWeightSquareTotal Y shell

/--
RH-optimized weighted pair-complexity donor.

This is strictly weaker than a uniform maximum row/fibre bound of the same
size because only the actual coefficient-weighted average is constrained.
-/
def CriticalHighShellWeightedPairComplexityRHLogSaving : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      WeightedPairComplexityFactorAt Y shell
        (C * (1 + upperShellHeight Y shell) /
          Real.rpow (upperFourthLogWeight Y shell) (6 + η))

/--
Exact fixed-log borderline weighted donor under the RH square-mass support.
-/
def CriticalHighShellWeightedPairComplexityRHBorderline : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      WeightedPairComplexityFactorAt Y shell
        (C * (1 + upperShellHeight Y shell) /
          ((upperFourthLogWeight Y shell) ^ 6 *
            (upperFourthLogLogWeight Y shell) ^ 4))

/-- Theoremic bridge target from weighted complexity to exact pair Dini. -/
def WeightedPairComplexityRHLogSavingToExactPairDini : Prop :=
  WeightedPairComplexityControlsCenteredEnergy →
  CriticalHighShellRHPairCorrelationSquareMassLaw →
  CriticalHighShellWeightedPairComplexityRHLogSaving →
    CriticalHighShellExactPairDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
