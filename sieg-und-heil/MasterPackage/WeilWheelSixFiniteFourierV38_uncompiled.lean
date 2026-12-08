import MasterPackage.WeilWheelSixSharpFrontierV37_uncompiled
import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilWheelSixFiniteFourierV38

open WeilTwoPointGramV36
open WeilWheelSixCovarianceV37
open WeilWheelSixSharpFrontierV37
open AttackOnTPC.TraceReceiver
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge

/-!
# V38 finite Fourier receiving bridge for the wheel-six TPC covariance

No continuous circle-integral identity is needed: the actual finite
ZMod DFT is already invertible over the pinned Mathlib foundation.

For M=N+1 cells the real part of the bilinear discrete Fourier identity
gives
  mean(a*b) = mean(a)*mean(b) + sum_{k != 0} Re(Fa(-k)Fb(k))/M^2.

The nonnegative sum of the negative parts of the nonzero cross
frequencies is a sufficient one-sided budget. A cofinal strict margin
below 9, with the classical first moments, gives actual TPC.

This is not a proof of the budget. The budget drops positive nonzero
cross-energy and may be strictly stronger than the original signed
margin. No reverse implication from TPC or HL is asserted.

Prepared source, not native-checked.
-/

theorem finite_inverse_sum {M : ℕ} [NeZero M]
    (g : ZMod M → ℂ) (j : ZMod M) :
    (∑ k : ZMod M, ZMod.stdAddChar (k*j) * ZMod.dft g k) =
      (M : ℂ)*g j := by
  have h := ZMod.invDFT_apply (ZMod.dft g) j
  rw [LinearEquiv.symm_apply_apply] at h
  simp only [smul_eq_mul] at h
  have hM : (M : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne M)
  calc
    _ = (M : ℂ)*((M : ℂ)⁻¹ *
        ∑ k : ZMod M, ZMod.stdAddChar (k*j)*ZMod.dft g k) := by
      rw [← mul_assoc, mul_inv_cancel₀ hM, one_mul]
    _ = _ := by rw [← h]

/-- Bilinear Parseval without any conjugation convention ambiguity. -/
theorem FINITE_DFT_BILINEAR_IDENTITY {M : ℕ} [NeZero M]
    (f g : ZMod M → ℂ) :
    (∑ k : ZMod M, ZMod.dft f (-k)*ZMod.dft g k) =
      (M : ℂ)*(∑ j : ZMod M, f j*g j) := by
  classical
  calc
    _ = ∑ k : ZMod M, ∑ j : ZMod M,
        f j*(ZMod.stdAddChar (k*j)*ZMod.dft g k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [ZMod.dft_apply f (-k), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [smul_eq_mul, mul_neg, neg_neg]
      rw [mul_comm j k]
      ring
    _ = ∑ j : ZMod M, f j*
        (∑ k : ZMod M, ZMod.stdAddChar (k*j)*ZMod.dft g k) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [finite_inverse_sum g]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Literal normalized real cross energy of one cyclic frequency. -/
def realCrossFrequency {M : ℕ} [NeZero M]
    (a b : ZMod M → ℝ) (k : ZMod M) : ℝ :=
  (ZMod.dft (fun j => (a j : ℂ)) (-k) *
    ZMod.dft (fun j => (b j : ℂ)) k).re / (M : ℝ)^2

/-- Every finite cross frequency is included, with no projection loss. -/
theorem FINITE_REAL_CROSS_ENERGY_IDENTITY {M : ℕ} [NeZero M]
    (a b : ZMod M → ℝ) :
    (∑ k : ZMod M, realCrossFrequency a b k) =
      (∑ j : ZMod M, a j*b j)/(M : ℝ) := by
  have hM : (M : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne M)
  have he :
      (∑ k : ZMod M,
        (ZMod.dft (fun j => (a j : ℂ)) (-k) *
          ZMod.dft (fun j => (b j : ℂ)) k).re) =
        (M : ℝ)*(∑ j : ZMod M, a j*b j) := by
    calc
      _ = (∑ k : ZMod M,
        ZMod.dft (fun j => (a j : ℂ)) (-k) *
          ZMod.dft (fun j => (b j : ℂ)) k).re := by
        rw [Complex.re_sum]
      _ = ((M : ℂ)*(∑ j : ZMod M, (a j : ℂ)*(b j : ℂ))).re :=
        congrArg Complex.re
          (FINITE_DFT_BILINEAR_IDENTITY
            (fun j => (a j : ℂ)) (fun j => (b j : ℂ)))
      _ = _ := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          mul_zero, sub_zero]
  unfold realCrossFrequency
  rw [← Finset.sum_div, he]
  field_simp [hM] <;> ring

/-- Zero frequency is exactly the product of the sample means. -/
theorem ZERO_CROSS_FREQUENCY_EQ_MEAN_PRODUCT {M : ℕ} [NeZero M]
    (a b : ZMod M → ℝ) :
    realCrossFrequency a b 0 =
      ((∑ j : ZMod M, a j)/(M : ℝ)) *
        ((∑ j : ZMod M, b j)/(M : ℝ)) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  unfold realCrossFrequency
  simp only [neg_zero, ZMod.dft_apply_zero, Complex.mul_re, Complex.re_sum,
    Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
    Finset.sum_const_zero, zero_mul, sub_zero]
  field_simp [hM] <;> ring

/-- The canonical cyclic sample is the actual range sample, not a resampling. -/
theorem zmod_succ_sum_eq_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ j : ZMod (N+1), f j.val) =
      ∑ n ∈ Finset.range (N+1), f n := by
  change (∑ j : Fin (N+1), f j.val) = _
  exact Fin.sum_univ_eq_sum_range f (N+1)

def wheelCrossFrequency (A : ℕ → ℝ) (N : ℕ)
    (k : ZMod (N+1)) : ℝ :=
  realCrossFrequency (fun j : ZMod (N+1) => leftCell A j.val)
    (fun j : ZMod (N+1) => rightCell A j.val) k

theorem WHEEL_CROSS_FREQUENCY_SUM_EQ_PRODUCT
    (A : ℕ → ℝ) (N : ℕ) :
    (∑ k : ZMod (N+1), wheelCrossFrequency A N k) =
      wheelProductMean A N := by
  unfold wheelCrossFrequency wheelProductMean cellMean
  rw [FINITE_REAL_CROSS_ENERGY_IDENTITY]
  rw [zmod_succ_sum_eq_range (fun n => leftCell A n*rightCell A n) N]

theorem WHEEL_ZERO_MODE_EQ_MEAN_PRODUCT
    (A : ℕ → ℝ) (N : ℕ) :
    wheelCrossFrequency A N 0 =
      cellMean (leftCell A) N * cellMean (rightCell A) N := by
  unfold wheelCrossFrequency cellMean
  rw [ZERO_CROSS_FREQUENCY_EQ_MEAN_PRODUCT,
    zmod_succ_sum_eq_range (leftCell A) N,
    zmod_succ_sum_eq_range (rightCell A) N]

/-- Signed sum over all nonzero frequencies. -/
def wheelNonzeroCrossEnergy (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.univ : Finset (ZMod (N+1))).erase 0,
    wheelCrossFrequency A N k

/-- Actual negative cross-energy budget, discarding positive terms. -/
def wheelNegativeCrossBudget (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.univ : Finset (ZMod (N+1))).erase 0,
    max 0 (-wheelCrossFrequency A N k)

/-- Actual positive cross-energy contribution, not an estimate. -/
def wheelPositiveCrossMass (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.univ : Finset (ZMod (N+1))).erase 0,
    max 0 (wheelCrossFrequency A N k)

theorem WHEEL_FOURIER_ZERO_PLUS_NONZERO
    (A : ℕ → ℝ) (N : ℕ) :
    wheelProductMean A N =
      cellMean (leftCell A) N * cellMean (rightCell A) N +
        wheelNonzeroCrossEnergy A N := by
  classical
  rw [← WHEEL_CROSS_FREQUENCY_SUM_EQ_PRODUCT A N,
    ← WHEEL_ZERO_MODE_EQ_MEAN_PRODUCT A N]
  unfold wheelNonzeroCrossEnergy
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ
    (0 : ZMod (N+1)))).symm.trans (add_comm _ _)

theorem wheelNonzeroCrossEnergy_eq_split (A : ℕ → ℝ) (N : ℕ) :
    wheelNonzeroCrossEnergy A N =
      wheelPositiveCrossMass A N-wheelNegativeCrossBudget A N := by
  unfold wheelNonzeroCrossEnergy wheelPositiveCrossMass wheelNegativeCrossBudget
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : 0 ≤ wheelCrossFrequency A N k
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · have hn : wheelCrossFrequency A N k ≤ 0 := le_of_not_ge h
    rw [max_eq_left hn, max_eq_right (by linarith)]
    ring

theorem wheelPositiveCrossMass_nonneg (A : ℕ → ℝ) (N : ℕ) :
    0 ≤ wheelPositiveCrossMass A N :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

theorem WHEEL_NEGATIVE_CROSS_BUDGET_LOWER_BOUND
    (A : ℕ → ℝ) (N : ℕ) :
    cellMean (leftCell A) N * cellMean (rightCell A) N -
      wheelNegativeCrossBudget A N ≤ wheelProductMean A N := by
  rw [WHEEL_FOURIER_ZERO_PLUS_NONZERO A N,
    wheelNonzeroCrossEnergy_eq_split A N]
  linarith [wheelPositiveCrossMass_nonneg A N]

/-- Only the zero mode uses the first-moment input. -/
theorem WHEEL_ZERO_MODE_TENDS_NINE
    (A : ℕ → ℝ) (h : WheelSixFirstMoments A) :
    Tendsto (fun N => wheelCrossFrequency A N 0) atTop (𝓝 (9 : ℝ)) := by
  have he : (fun N => wheelCrossFrequency A N 0) =
      fun N => cellMean (leftCell A) N*cellMean (rightCell A) N :=
    funext (WHEEL_ZERO_MODE_EQ_MEAN_PRODUCT A)
  rw [he]
  convert h.1.mul h.2 using 1 <;> norm_num

/-- Strict negative spectral budget: a sufficient, not equivalent, frontier. -/
def WheelNegativeFourierMargin (A : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ R : ℕ, ∃ N : ℕ, R ≤ N ∧ 0 < N ∧
      wheelNegativeCrossBudget A N ≤ 9-δ

theorem WHEEL_NEGATIVE_FOURIER_MARGIN_TO_PRODUCT_MARGIN
    (A : ℕ → ℝ) (hMeans : WheelSixFirstMoments A)
    (h : WheelNegativeFourierMargin A) :
    CofinalPositive (wheelProductMean A) := by
  obtain ⟨δ, hδ, hN⟩ := h
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.1 (WHEEL_ZERO_MODE_TENDS_NINE A hMeans)).1
      (9-δ/2) (by linarith))
  refine ⟨δ/2, by positivity, ?_⟩
  intro R
  obtain ⟨N, hNR, hNp, hb⟩ := hN (max K R)
  have hz := hK N ((le_max_left K R).trans hNR)
  rw [WHEEL_ZERO_MODE_EQ_MEAN_PRODUCT A N] at hz
  have hl := WHEEL_NEGATIVE_CROSS_BUDGET_LOWER_BOUND A N
  exact ⟨N, (le_max_right K R).trans hNR, hNp, by linarith⟩

theorem WHEEL_NEGATIVE_FOURIER_MARGIN_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelSixFirstMoments A)
    (h : WheelNegativeFourierMargin A) :
    AttackOnTPC.TwinPrimeConjecture :=
  PRIME_LOG_MARGIN_TO_TPC A hA
    (wheelProductMargin_to_primeLogMargin A hA
      (WHEEL_NEGATIVE_FOURIER_MARGIN_TO_PRODUCT_MARGIN A hMeans h))

theorem WEIL_NEGATIVE_FOURIER_MARGIN_TO_TPC
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hAP : LiteralModSixPrimeLogMeans)
    (h : WheelNegativeFourierMargin weilReadout) :
    AttackOnTPC.TwinPrimeConjecture := by
  have hA := WEIL_EXACT_RATIO_READOUT hW hRH
  exact WHEEL_NEGATIVE_FOURIER_MARGIN_TO_TPC weilReadout hA
    ((WHEEL_FIRST_MOMENTS_IFF_LITERAL_AP weilReadout hA).mpr hAP) h

/-- The old centered covariance is asymptotically the nonzero cross sum. -/
theorem WHEEL_CENTERED_MINUS_NONZERO_TENDS_ZERO
    (A : ℕ → ℝ) (h : WheelSixFirstMoments A) :
    Tendsto (fun N => wheelCenteredCovariance A N -
      wheelNonzeroCrossEnergy A N) atTop (𝓝 0) := by
  have he : (fun N => wheelCenteredCovariance A N -
      wheelNonzeroCrossEnergy A N) =
      fun N => (cellMean (leftCell A) N-3)*(cellMean (rightCell A) N-3) := by
    funext N
    have hc := WHEEL_PRODUCT_CENTERING_IDENTITY A N
    have hf := WHEEL_FOURIER_ZERO_PLUS_NONZERO A N
    nlinarith only [hc,hf]
  rw [he]
  have hl := h.1.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3))
  have hr := h.2.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3))
  simpa only [sub_self, zero_mul] using hl.mul hr

end MasterPackage.WeilWheelSixFiniteFourierV38

#print axioms MasterPackage.WeilWheelSixFiniteFourierV38.FINITE_DFT_BILINEAR_IDENTITY
#print axioms MasterPackage.WeilWheelSixFiniteFourierV38.FINITE_REAL_CROSS_ENERGY_IDENTITY
#print axioms MasterPackage.WeilWheelSixFiniteFourierV38.WHEEL_FOURIER_ZERO_PLUS_NONZERO
#print axioms MasterPackage.WeilWheelSixFiniteFourierV38.WHEEL_NEGATIVE_CROSS_BUDGET_LOWER_BOUND
#print axioms MasterPackage.WeilWheelSixFiniteFourierV38.WEIL_NEGATIVE_FOURIER_MARGIN_TO_TPC
#print axioms MasterPackage.WeilWheelSixFiniteFourierV38.WHEEL_CENTERED_MINUS_NONZERO_TENDS_ZERO
