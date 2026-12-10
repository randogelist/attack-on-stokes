import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairMixingSchur_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.RHPairCorrelationSquareMass_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairComplexityRHSquareMass_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.KernelIdentity_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FiniteSymmetricSchur_uncompiled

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

/-- Exact collision energy is bounded by the coefficient-weighted fibre count. -/
theorem weightedCollisionEnergyBound :
    WeightedCollisionEnergyBound := by
  intro Y shell
  let b : UpperFourthPair Y shell → ℝ :=
    fun P => upperFourthPairWeight Y shell P
  let K : UpperFourthPair Y shell → UpperFourthPair Y shell → ℝ :=
    fun P Q =>
      if upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q then 1 else 0
  have hK0 : ∀ P Q, 0 ≤ K P Q := by
    intro P Q
    dsimp [K]
    split <;> norm_num
  have hKsym : ∀ P Q, K P Q = K Q P := by
    intro P Q
    dsimp [K]
    by_cases h :
        upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q
    · simp [h, h.symm]
    · simp [h, Ne.symm h]
  have h :=
    finite_symmetric_kernel_quadratic_le b K hK0 hKsym
  have hleft :
      (∑ P : UpperFourthPair Y shell,
        ∑ Q : UpperFourthPair Y shell, b P * b Q * K P Q)
        =
      upperFourthExactPairCollisionEnergy Y shell := by
    unfold upperFourthExactPairCollisionEnergy
    dsimp [b, K]
    apply Finset.sum_congr rfl
    intro P _
    apply Finset.sum_congr rfl
    intro Q _
    by_cases hf :
        upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q
    · simp [hf]
    · simp [hf]
  have hright :
      (∑ P : UpperFourthPair Y shell,
        (b P) ^ 2 * ∑ Q : UpperFourthPair Y shell, K P Q)
        =
      upperFourthWeightedCollisionComplexity Y shell := by
    unfold upperFourthWeightedCollisionComplexity
    dsimp [b, K]
    apply Finset.sum_congr rfl
    intro P _
    congr 1
    unfold upperFourthPairCollisionFiber
    rw [Finset.sum_filter]
    simp [eq_comm]
  rw [hleft, hright] at h
  exact h

/-- Absolute nonzero mixing is bounded by the coefficient-weighted Schur rows. -/
theorem weightedNonzeroMixingBound :
    WeightedNonzeroMixingBound := by
  intro Y shell
  let b : UpperFourthPair Y shell → ℝ :=
    fun P => |upperFourthPairWeight Y shell P|
  let K : UpperFourthPair Y shell → UpperFourthPair Y shell → ℝ :=
    fun P Q =>
      if upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q then 0
      else
        |(upperFourthCellKernel Y
          (upperFourthPairFrequency Y shell P -
            upperFourthPairFrequency Y shell Q)).re|
  have hK0 : ∀ P Q, 0 ≤ K P Q := by
    intro P Q
    dsimp [K]
    split <;> positivity
  have hKsym : ∀ P Q, K P Q = K Q P := by
    intro P Q
    dsimp [K]
    by_cases hf :
        upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q
    · simp [hf, hf.symm]
    · simp [hf, Ne.symm hf, upperFourthCellKernel_re_abs_comm Y shell P Q]
  have hquad :=
    finite_symmetric_kernel_quadratic_le b K hK0 hKsym
  have habs :
      |upperFourthNonzeroPairMixingEnergy Y shell| ≤
        ∑ P : UpperFourthPair Y shell,
          ∑ Q : UpperFourthPair Y shell, b P * b Q * K P Q := by
    unfold upperFourthNonzeroPairMixingEnergy
    calc
      |∑ P : UpperFourthPair Y shell,
          ∑ Q : UpperFourthPair Y shell,
            (if upperFourthPairFrequency Y shell P =
                upperFourthPairFrequency Y shell Q then
              0
            else
              upperFourthPairWeight Y shell P *
                upperFourthPairWeight Y shell Q *
                (upperFourthCellKernel Y
                  (upperFourthPairFrequency Y shell P -
                    upperFourthPairFrequency Y shell Q)).re)|
        ≤
        ∑ P : UpperFourthPair Y shell,
          |∑ Q : UpperFourthPair Y shell,
            (if upperFourthPairFrequency Y shell P =
                upperFourthPairFrequency Y shell Q then
              0
            else
              upperFourthPairWeight Y shell P *
                upperFourthPairWeight Y shell Q *
                (upperFourthCellKernel Y
                  (upperFourthPairFrequency Y shell P -
                    upperFourthPairFrequency Y shell Q)).re)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤
        ∑ P : UpperFourthPair Y shell,
          ∑ Q : UpperFourthPair Y shell,
            |if upperFourthPairFrequency Y shell P =
                upperFourthPairFrequency Y shell Q then
              0
            else
              upperFourthPairWeight Y shell P *
                upperFourthPairWeight Y shell Q *
                (upperFourthCellKernel Y
                  (upperFourthPairFrequency Y shell P -
                    upperFourthPairFrequency Y shell Q)).re| := by
          apply Finset.sum_le_sum
          intro P _
          exact Finset.abs_sum_le_sum_abs _ _
      _ =
        ∑ P : UpperFourthPair Y shell,
          ∑ Q : UpperFourthPair Y shell, b P * b Q * K P Q := by
          apply Finset.sum_congr rfl
          intro P _
          apply Finset.sum_congr rfl
          intro Q _
          dsimp [b, K]
          by_cases hf :
              upperFourthPairFrequency Y shell P =
                upperFourthPairFrequency Y shell Q
          · simp [hf]
          · simp [hf, abs_mul]
  have hright :
      (∑ P : UpperFourthPair Y shell,
        (b P) ^ 2 * ∑ Q : UpperFourthPair Y shell, K P Q)
        =
      upperFourthWeightedSchurComplexity Y shell := by
    unfold upperFourthWeightedSchurComplexity
      upperFourthNonzeroKernelRowMass
    dsimp [b, K]
    apply Finset.sum_congr rfl
    intro P _
    rw [sq_abs]
  exact habs.trans (hquad.trans_eq hright)

theorem weightedPairComplexityControlsCenteredEnergy :
    WeightedPairComplexityControlsCenteredEnergy :=
  ⟨weightedCollisionEnergyBound, weightedNonzeroMixingBound⟩

/-- The weighted pair complexity directly controls the centered pair energy. -/
theorem centeredPairEnergy_le_weightedPairComplexity
    (Y shell : ℕ) :
    upperFourthCenteredPairSumEnergy Y shell ≤
      upperFourthWeightedPairComplexity Y shell := by
  have hExact := weightedCollisionEnergyBound Y shell
  have hMixAbs := weightedNonzeroMixingBound Y shell
  have hMix :
      upperFourthNonzeroPairMixingEnergy Y shell ≤
        upperFourthWeightedSchurComplexity Y shell :=
    (le_abs_self _).trans hMixAbs
  have hWick : 0 ≤ upperFourthPairSumWickUpper Y shell := by
    unfold upperFourthPairSumWickUpper
    positivity
  rw [upperFourthCenteredPairSumEnergy_eq_excess_add_mixing]
  unfold upperFourthExactCollisionExcess upperFourthWeightedPairComplexity
  calc
    upperFourthExactPairCollisionEnergy Y shell -
          upperFourthPairSumWickUpper Y shell +
        upperFourthNonzeroPairMixingEnergy Y shell
      ≤ upperFourthExactPairCollisionEnergy Y shell +
          upperFourthNonzeroPairMixingEnergy Y shell := by
            linarith
    _ ≤ upperFourthWeightedCollisionComplexity Y shell +
          upperFourthWeightedSchurComplexity Y shell :=
      add_le_add hExact hMix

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
