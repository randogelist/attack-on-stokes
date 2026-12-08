import MasterPackage.WeilFiniteKernelStabilityV42_uncompiled
import MasterPackage.WeilLocalNumericalMargin_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilNormalizedKernelErrorV43

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open WeilFiniteKernelStabilityV42
open WeilUniformCertificateHeightV41
open WeilLocalNumericalMargin_uncompiled
open WeilLocalThreeHalvesHeight_uncompiled

/-! UNCOMPILED. The actual normalized finite zero kernel has a small
Lipschitz constant O(n^(-1/2)), not the large inverse-isolation-radius
factor used for the discarded spectral tail. The error on the retained
zero list is therefore controlled by a weighted l1 location budget.
Exact zero list, exact multiplicities, correction error, and arithmetic
rounding error are explicit independent premises. -/

theorem isolationRadius_le_inv_two_n (n : ℕ) (hn : 2 ≤ n) :
    isolationRadius n ≤ 1 / (2 * (n : ℝ)) := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg := (log_gap_bounds (x := (n : ℝ) + 1) (y := (n : ℝ))
    hx (by linarith)).2
  have hgap := (radius_gap_bounds n).2
  unfold frequency at hgap
  push_cast at hgap
  have hu : 2 * isolationRadius n ≤ 1 / (n : ℝ) := by
    have h : ((n : ℝ) + 1 - (n : ℝ)) / (n : ℝ) = 1 / (n : ℝ) := by
      ring
    rw [h] at hg
    exact hgap.trans hg
  rw [show (1 : ℝ) / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 by ring]
  linarith only [hu]

/-- Retaining the isolation radius in the product gives the cancellation. -/
theorem NORMALIZED_KERNEL_LIPSCHITZ_BOUND
    (n : ℕ) (hn : 2 ≤ n) :
    readoutScale n * kernelLipschitzBound n ≤
      3 / Real.sqrt (n : ℝ) := by
  let d := isolationRadius n
  let s := Real.sqrt (n : ℝ)
  let l := Real.log (n : ℝ)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hx.le
  have hd : 0 < d := radius_pos hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hl : (1 / 2 : ℝ) ≤ l :=
    hlog2.trans (Real.log_le_log (by norm_num) hnR)
  have hl0 : 0 < l := by linarith
  have hd1 : d ≤ 1 := (ISOLATION_RADIUS_EXPLICIT_BOUNDS n hn).2
  have hdSmall : d ≤ 1 / (2 * (n : ℝ)) := isolationRadius_le_inv_two_n n hn
  have hBracket : 1 + d + l ≤ 6 * l := by linarith only [hd1, hl]
  have hdn : d * (2 * (n : ℝ)) ≤ 1 :=
    (le_div_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mp hdSmall
  have hNorm : readoutScale n * kernelLipschitzBound n =
      s / l * d * (1 + d + l) := by
    unfold readoutScale kernelLipschitzBound frequency
    dsimp [s, l, d]
    field_simp [Real.pi_ne_zero, hl0.ne'] <;> ring
  rw [hNorm]
  calc
    _ ≤ s / l * d * (6 * l) :=
      mul_le_mul_of_nonneg_left hBracket (by positivity)
    _ = 6 * s * d := by field_simp [hl0.ne'] <;> ring
    _ ≤ _ := by
      apply (le_div_iff₀ hs).mpr
      calc
        (6 * s * d) * s = 6 * d * s ^ 2 := by ring
        _ = 6 * d * (n : ℝ) := by rw [hsq]
        _ ≤ 3 := by nlinarith only [hdn]

def zeroLocationBudget (S : Finset ℝ) (z : ℝ → ℝ) : ℝ :=
  ∑ t ∈ S, (multiplicity principal t : ℝ) * |t - z t|

def finitePerturbedZeroSum (M n : ℕ) (S : Finset ℝ)
    (z : ℝ → ℝ) : ℝ :=
  ∑ t ∈ S, (multiplicity principal t : ℝ) * compactWeilKernel M n (z t)

theorem zeroLocationBudget_nonneg (S : Finset ℝ) (z : ℝ → ℝ) :
    0 ≤ zeroLocationBudget S z := by
  unfold zeroLocationBudget
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (abs_nonneg _))

/-- The finite list is anchored at the actual zeros; perturb only their
locations. Multiplicity errors are deliberately not absorbed silently. -/
theorem FINITE_ZERO_LOCATION_ERROR_BOUND
    (M n : ℕ) (hn : 2 ≤ n) (S : Finset ℝ)
    (hComplete : CompleteZeroWindow M S) (z : ℝ → ℝ) :
    |zeroStatistic principal (cutoffTest M n) -
      finitePerturbedZeroSum M n S z| ≤
      kernelLipschitzBound n * zeroLocationBudget S z := by
  rw [ZERO_STATISTIC_EQ_COMPLETE_FINITE_SUM M n S hComplete]
  unfold finitePerturbedZeroSum zeroLocationBudget
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ S, |(multiplicity principal t : ℝ) * compactWeilKernel M n t -
        (multiplicity principal t : ℝ) * compactWeilKernel M n (z t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ S, kernelLipschitzBound n *
        ((multiplicity principal t : ℝ) * |t - z t|) := by
      apply Finset.sum_le_sum
      intro t ht
      have hm : 0 ≤ (multiplicity principal t : ℝ) := by positivity
      rw [← mul_sub, abs_mul, abs_of_nonneg hm]
      calc
        _ ≤ (multiplicity principal t : ℝ) *
            (kernelLipschitzBound n * |t - z t|) :=
          mul_le_mul_of_nonneg_left
            (COMPACT_WEIL_KERNEL_ABS_DIFFERENCE_LE M n hn t (z t)) hm
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

def finiteReadoutApprox (M : ℕ) (S : Finset ℝ) (z : ℝ → ℝ)
    (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  readoutScale n * (c n - finitePerturbedZeroSum M n S z)

theorem FINITE_READOUT_APPROX_ERROR
    (M n : ℕ) (hn : 2 ≤ n) (S : Finset ℝ)
    (hComplete : CompleteZeroWindow M S) (z : ℝ → ℝ)
    (c : ℕ → ℝ) :
    |finiteReadoutApprox M S z c n - middleReadout M n| ≤
      readoutScale n * |c n - correction n| +
      (3 / Real.sqrt (n : ℝ)) * zeroLocationBudget S z := by
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : 0 ≤ readoutScale n := by unfold readoutScale; positivity
  have hLoc := FINITE_ZERO_LOCATION_ERROR_BOUND M n hn S hComplete z
  have hL := NORMALIZED_KERNEL_LIPSCHITZ_BOUND n hn
  have hB := zeroLocationBudget_nonneg S z
  unfold finiteReadoutApprox middleReadout
  rw [if_pos hn, ← mul_sub]
  rw [show c n - finitePerturbedZeroSum M n S z -
    (correction n - zeroStatistic principal (cutoffTest M n)) =
      (c n - correction n) +
      (zeroStatistic principal (cutoffTest M n) - finitePerturbedZeroSum M n S z) by ring]
  rw [abs_mul, abs_of_nonneg hs]
  calc
    _ ≤ readoutScale n * (|c n - correction n| +
        |zeroStatistic principal (cutoffTest M n) - finitePerturbedZeroSum M n S z|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hs
    _ ≤ readoutScale n * (|c n - correction n| +
        kernelLipschitzBound n * zeroLocationBudget S z) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hLoc _) hs
    _ = readoutScale n * |c n - correction n| +
        (readoutScale n * kernelLipschitzBound n) * zeroLocationBudget S z := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hL hB) _

/-- Explicit allocation: location budget sqrt(X)/384, scaled correction
error 1/128, and final evaluation error 1/128. Their total is at most
3/128 < 1/32, so the existing local numerical receiver applies. -/
theorem FINITE_ZERO_BUDGET_TO_LOCAL_NUMERICAL_ACCURACY
    (a X Y : ℕ) (hX : 1 ≤ X)
    (S : Finset ℝ) (hComplete : CompleteZeroWindow (localThreeHalvesHeight a Y) S)
    (z : ℝ → ℝ) (c u : ℕ → ℝ)
    (hLoc : zeroLocationBudget S z ≤ Real.sqrt (X : ℝ) / 384)
    (hCorr : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      readoutScale n * |c n - correction n| ≤ 1 / 128)
    (hRound : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - finiteReadoutApprox (localThreeHalvesHeight a Y) S z c n| ≤ 1 / 128) :
    LocalNumericalAccuracy a X Y u := by
  intro n hnX hnY
  let M := localThreeHalvesHeight a Y
  have hn : 2 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sqrt_pos.2 hn0
  have hsq := Real.sqrt_le_sqrt (show (X : ℝ) ≤ (n : ℝ) by exact_mod_cast hnX.le)
  have hlocSmall : (3 / Real.sqrt (n : ℝ)) * zeroLocationBudget S z ≤ 1 / 128 := by
    calc
      _ ≤ (3 / Real.sqrt (n : ℝ)) * (Real.sqrt (X : ℝ) / 384) :=
        mul_le_mul_of_nonneg_left hLoc (by positivity)
      _ ≤ (3 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 384) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num))
          (by positivity)
      _ = _ := by field_simp [hs.ne'] <;> ring
  have hMid := FINITE_READOUT_APPROX_ERROR M n hn S hComplete z c
  have hMid' : |finiteReadoutApprox M S z c n - middleReadout M n| ≤ 2 / 128 :=
    hMid.trans (by linarith only [hCorr n hnX hnY, hlocSmall])
  calc
    _ = |(u n - finiteReadoutApprox M S z c n) +
        (finiteReadoutApprox M S z c n - middleReadout M n)| := by
      congr 1
      ring
    _ ≤ |u n - finiteReadoutApprox M S z c n| +
        |finiteReadoutApprox M S z c n - middleReadout M n| := abs_add_le _ _
    _ ≤ (1 / 128 : ℝ) + 2 / 128 := add_le_add (hRound n hnX hnY) hMid'
    _ ≤ _ := by norm_num

end MasterPackage.WeilNormalizedKernelErrorV43
