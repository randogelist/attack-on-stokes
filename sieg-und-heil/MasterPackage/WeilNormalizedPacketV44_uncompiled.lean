import MasterPackage.WeilNormalizedKernelErrorV43_uncompiled
import MasterPackage.WeilFiniteNumericalPacketV42_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilNormalizedPacketV44

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilFiniteKernelStabilityV42
open WeilNormalizedKernelErrorV43

/-! UNCOMPILED. Normalize before allocating finite numerical error.
The ordinate and multiplicity perturbations are both controlled by
small normalized kernel bounds. The kernel values and correction
are supplied in normalized units, including normalization errors.
Completeness of the zero list remains an independent input. -/

def normalizedKernel (M n : ℕ) (t : ℝ) : ℝ :=
  readoutScale n * compactWeilKernel M n t

theorem readoutScale_nonneg (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ readoutScale n := by
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < n by omega))
  unfold readoutScale
  positivity

theorem NORMALIZED_KERNEL_ABS_BOUND
    (M n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    |normalizedKernel M n t| ≤ 1 / Real.sqrt (n : ℝ) := by
  let s := Real.sqrt (n : ℝ)
  let d := isolationRadius n
  let l := Real.log (n : ℝ)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hx.le
  have hd : 0 < d := radius_pos hn
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    exact hh
  have hl : (1 / 2 : ℝ) ≤ l :=
    hl2.trans (Real.log_le_log (by norm_num) hnR)
  have hl0 : 0 < l := by linarith
  have hScale := readoutScale_nonneg n hn
  have hCut := cutoff_bounds M t
  have hKernel : |compactWeilKernel M n t| ≤ d / Real.pi := by
    unfold compactWeilKernel
    rw [abs_mul, abs_of_nonneg hCut.1]
    calc
      _ ≤ 1 * (d / Real.pi) :=
        mul_le_mul hCut.2 (abs_realTest_le_amplitude n hn t)
          (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hD := isolationRadius_le_inv_two_n n hn
  have hDN : d * (2 * (n : ℝ)) ≤ 1 :=
    (le_div_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mp hD
  have hSL : s / l ≤ 2 * s := by
    apply (div_le_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * s by positivity)
    linarith only [hh]
  unfold normalizedKernel
  rw [abs_mul, abs_of_nonneg hScale]
  calc
    _ ≤ readoutScale n * (d / Real.pi) :=
      mul_le_mul_of_nonneg_left hKernel hScale
    _ = (s / l) * d := by
      unfold readoutScale
      dsimp [s, l]
      field_simp [Real.pi_ne_zero, show Real.log (n : ℝ) ≠ 0 from hl0.ne'] <;> ring
    _ ≤ (2 * s) * d := mul_le_mul_of_nonneg_right hSL hd.le
    _ ≤ 1 / s := by
      apply (le_div_iff₀ hs).mpr
      calc
        _ = 2 * d * s ^ 2 := by ring
        _ = 2 * d * (n : ℝ) := by rw [hsq]
        _ ≤ _ := by linarith only [hDN]

theorem NORMALIZED_KERNEL_LOCATION_BOUND
    (M n : ℕ) (hn : 2 ≤ n) (t u : ℝ) :
    |normalizedKernel M n t - normalizedKernel M n u| ≤
      (3 / Real.sqrt (n : ℝ)) * |t-u| := by
  have hs := readoutScale_nonneg n hn
  have h := COMPACT_WEIL_KERNEL_ABS_DIFFERENCE_LE M n hn t u
  unfold normalizedKernel
  rw [← mul_sub, abs_mul, abs_of_nonneg hs]
  calc
    _ ≤ readoutScale n * (kernelLipschitzBound n * |t-u|) :=
      mul_le_mul_of_nonneg_left h hs
    _ = (readoutScale n * kernelLipschitzBound n) * |t-u| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (NORMALIZED_KERNEL_LIPSCHITZ_BOUND n hn) (abs_nonneg _)

/-- The finite list is anchored at the exact zeros. Numerical values
of the weights and kernels need not be exact. The correction includes
the readout scaling; its numerical error is measured in final units. -/
structure NormalizedPacket (M : ℕ) where
  zeros : Finset ℝ
  complete : CompleteZeroWindow M zeros
  inside : ∀ t ∈ zeros, |t| ≤ (M : ℝ) + 1
  center : ℝ → ℝ
  weight : ℝ → ℝ
  kernelValue : ℕ → ℝ → ℝ
  correctionValue : ℕ → ℝ
  output : ℕ → ℝ

namespace NormalizedPacket
variable {M : ℕ} (P : NormalizedPacket M)

def locationError : ℝ := zeroLocationBudget P.zeros P.center

def weightError : ℝ :=
  ∑ t ∈ P.zeros, |P.weight t - (multiplicity principal t : ℝ)|

def kernelError (n : ℕ) : ℝ :=
  ∑ t ∈ P.zeros, |P.weight t| *
    |P.kernelValue n t - normalizedKernel M n (P.center t)|

def approximateSum (n : ℕ) : ℝ :=
  ∑ t ∈ P.zeros, P.weight t * P.kernelValue n t

def correctionError (n : ℕ) : ℝ :=
  |P.correctionValue n - readoutScale n * correction n|

def roundingError (n : ℕ) : ℝ :=
  |P.output n - (P.correctionValue n - P.approximateSum n)|

theorem weightError_nonneg : 0 ≤ P.weightError := by
  unfold weightError
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem locationError_nonneg : 0 ≤ P.locationError :=
  zeroLocationBudget_nonneg _ _

/-- Split the three independent errors before summation. In particular
the location term uses true multiplicity, not an inflated approximate
multiplicity. -/
theorem normalizedTermError (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    |P.weight t * P.kernelValue n t -
        (multiplicity principal t : ℝ) * normalizedKernel M n t| ≤
      |P.weight t| *
        |P.kernelValue n t - normalizedKernel M n (P.center t)| +
      (1 / Real.sqrt (n : ℝ)) *
        |P.weight t - (multiplicity principal t : ℝ)| +
      (3 / Real.sqrt (n : ℝ)) *
        ((multiplicity principal t : ℝ) * |t - P.center t|) := by
  let w := P.weight t
  let m : ℝ := (multiplicity principal t : ℝ)
  let v := P.kernelValue n t
  let k := normalizedKernel M n (P.center t)
  let q := normalizedKernel M n t
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have ha : |k| ≤ 1 / Real.sqrt (n : ℝ) :=
    NORMALIZED_KERNEL_ABS_BOUND M n hn (P.center t)
  have hl : |k-q| ≤ (3 / Real.sqrt (n : ℝ)) * |t-P.center t| := by
    rw [abs_sub_comm t (P.center t)]
    exact NORMALIZED_KERNEL_LOCATION_BOUND M n hn (P.center t) t
  change |w*v-m*q| ≤ |w|*|v-k| +
    (1 / Real.sqrt (n : ℝ))*|w-m| +
    (3 / Real.sqrt (n : ℝ))*(m*|t-P.center t|)
  rw [show w*v-m*q = (w*(v-k)+(w-m)*k)+m*(k-q) by ring]
  calc
    _ ≤ |w*(v-k)+(w-m)*k| + |m*(k-q)| := abs_add_le _ _
    _ ≤ (|w*(v-k)|+|(w-m)*k|)+|m*(k-q)| :=
      add_le_add_right (abs_add_le _ _) _
    _ = |w|*|v-k|+|w-m|*|k|+m*|k-q| := by
      simp only [abs_mul, abs_of_nonneg hm]
    _ ≤ |w|*|v-k|+|w-m|*(1/Real.sqrt (n : ℝ))+
        m*((3/Real.sqrt (n : ℝ))*|t-P.center t|) :=
      add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) _)
        (mul_le_mul_of_nonneg_left hl hm)
    _ = _ := by ring

theorem NORMALIZED_ZERO_SUM_ERROR (n : ℕ) (hn : 2 ≤ n) :
    |P.approximateSum n -
        readoutScale n * zeroStatistic principal (cutoffTest M n)| ≤
      P.kernelError n +
      (1 / Real.sqrt (n : ℝ)) * P.weightError +
      (3 / Real.sqrt (n : ℝ)) * P.locationError := by
  rw [ZERO_STATISTIC_EQ_COMPLETE_FINITE_SUM M n P.zeros P.complete]
  unfold approximateSum kernelError weightError locationError zeroLocationBudget
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ P.zeros,
      |P.weight t * P.kernelValue n t -
        readoutScale n * ((multiplicity principal t : ℝ) * compactWeilKernel M n t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ P.zeros,
      (|P.weight t| * |P.kernelValue n t - normalizedKernel M n (P.center t)| +
        (1 / Real.sqrt (n : ℝ)) * |P.weight t - (multiplicity principal t : ℝ)| +
        (3 / Real.sqrt (n : ℝ)) *
          ((multiplicity principal t : ℝ) * |t - P.center t|)) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [show readoutScale n * ((multiplicity principal t : ℝ) *
        compactWeilKernel M n t) =
        (multiplicity principal t : ℝ) * normalizedKernel M n t by
          unfold normalizedKernel; ring]
      exact P.normalizedTermError n hn t
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- The complete finite readout budget, including errors incurred in
normalization and final arithmetic. No numerical evaluation is assumed
exact except the reference mathematical quantities in the error bounds. -/
theorem NORMALIZED_PACKET_OUTPUT_ERROR (n : ℕ) (hn : 2 ≤ n) :
    |P.output n - middleReadout M n| ≤
      P.roundingError n + P.correctionError n + P.kernelError n +
        (1 / Real.sqrt (n : ℝ)) * P.weightError +
        (3 / Real.sqrt (n : ℝ)) * P.locationError := by
  have hz := P.NORMALIZED_ZERO_SUM_ERROR n hn
  unfold middleReadout
  rw [if_pos hn, mul_sub]
  rw [show P.output n -
      (readoutScale n * correction n -
        readoutScale n * zeroStatistic principal (cutoffTest M n)) =
      (P.output n - (P.correctionValue n - P.approximateSum n)) +
        ((P.correctionValue n - readoutScale n * correction n) -
         (P.approximateSum n - readoutScale n *
           zeroStatistic principal (cutoffTest M n))) by ring]
  apply (abs_add_le _ _).trans
  have hh := abs_sub_le (P.correctionValue n - readoutScale n * correction n)
    (P.approximateSum n - readoutScale n * zeroStatistic principal (cutoffTest M n))
  unfold roundingError correctionError
  linarith only [hh, hz]

end NormalizedPacket
end MasterPackage.WeilNormalizedPacketV44
