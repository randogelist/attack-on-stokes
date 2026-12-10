import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthCorrelation_uncompiled
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
noncomputable section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Signed coefficient attached to one coordinate of the fixed fourth wavelet. -/
def upperFourthComplexCoefficient
    (Y shell : ℕ) (i : Fin (upperFourthWaveletPacket Y shell).n) : ℝ :=
  ((upperFourthWaveletPacket Y shell).coefficient i).sine

/-- Positive-frequency complex polynomial for the signed fixed fourth wavelet. -/
def upperFourthComplexSignal (Y shell : ℕ) (t : ℝ) : ℂ :=
  ∑ i : Fin (upperFourthWaveletPacket Y shell).n,
    (upperFourthComplexCoefficient Y shell i : ℂ) *
      Complex.exp
        (Complex.I *
          ((upperFourthWaveletPacket Y shell).frequency i * t))

/--
The real fixed-fourth wavelet is exactly the imaginary part of the signed
positive-frequency complex polynomial.
-/
theorem upperFourthComplexSignal_im_eq
    (Y shell : ℕ) (t : ℝ) :
    (upperFourthComplexSignal Y shell t).im =
      (upperFourthWaveletPacket Y shell).signal t := by
  unfold upperFourthComplexSignal upperFourthComplexCoefficient
    FinitePhasePacket.signal
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have harg :
      Complex.I *
          (((upperFourthWaveletPacket Y shell).frequency i * t : ℝ) : ℂ)
        =
      (((upperFourthWaveletPacket Y shell).frequency i * t : ℝ) : ℂ) *
        Complex.I := by
    ring
  rw [harg, Complex.exp_ofReal_mul_I_im]
  simp

/-- Pointwise real-wavelet domination by the complex pair-sum polynomial. -/
theorem upperFourthWavelet_abs_le_complexNorm
    (Y shell : ℕ) (t : ℝ) :
    |(upperFourthWaveletPacket Y shell).signal t| ≤
      ‖upperFourthComplexSignal Y shell t‖ := by
  rw [← upperFourthComplexSignal_im_eq]
  exact Complex.abs_im_le_norm _

/-- Ordered pairs of fixed-fourth wavelet coordinates. -/
abbrev UpperFourthPair (Y shell : ℕ) :=
  Fin (upperFourthWaveletPacket Y shell).n ×
    Fin (upperFourthWaveletPacket Y shell).n

/-- Product coefficient of one ordered pair. -/
def upperFourthPairWeight
    (Y shell : ℕ) (P : UpperFourthPair Y shell) : ℝ :=
  upperFourthComplexCoefficient Y shell P.1 *
    upperFourthComplexCoefficient Y shell P.2

/-- Pair-sum ordinate of one ordered pair. -/
def upperFourthPairFrequency
    (Y shell : ℕ) (P : UpperFourthPair Y shell) : ℝ :=
  (upperFourthWaveletPacket Y shell).frequency P.1 +
    (upperFourthWaveletPacket Y shell).frequency P.2

/-- Complex pair polynomial attached to the fixed-fourth wavelet. -/
def upperFourthPairSignal (Y shell : ℕ) (t : ℝ) : ℂ :=
  ∑ P : UpperFourthPair Y shell,
    (upperFourthPairWeight Y shell P : ℂ) *
      Complex.exp
        (Complex.I * (upperFourthPairFrequency Y shell P * t))

/-- The ordered-pair polynomial is exactly the square of the complex wavelet. -/
theorem upperFourthPairSignal_eq_sq
    (Y shell : ℕ) (t : ℝ) :
    upperFourthPairSignal Y shell t =
      (upperFourthComplexSignal Y shell t) ^ 2 := by
  unfold upperFourthPairSignal upperFourthPairWeight
    upperFourthPairFrequency upperFourthComplexSignal
  rw [pow_two, Fintype.sum_mul_sum, ← Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro P
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The complex fourth wavelet fourth power equals the pair-polynomial norm square. -/
theorem upperFourthComplexNormFourth_eq_pairNormSq
    (Y shell : ℕ) (t : ℝ) :
    ‖upperFourthComplexSignal Y shell t‖ ^ 4 =
      ‖upperFourthPairSignal Y shell t‖ ^ 2 := by
  rw [upperFourthPairSignal_eq_sq, norm_pow]
  ring

/-- The real WA07 wavelet fourth power is pointwise dominated by pair energy. -/
theorem upperFourthWaveletFourth_le_pairNormSq
    (Y shell : ℕ) (t : ℝ) :
    |(upperFourthWaveletPacket Y shell).signal t| ^ 4 ≤
      ‖upperFourthPairSignal Y shell t‖ ^ 2 := by
  have h := upperFourthWavelet_abs_le_complexNorm Y shell t
  have hpow :
      |(upperFourthWaveletPacket Y shell).signal t| ^ 4 ≤
        ‖upperFourthComplexSignal Y shell t‖ ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) h 4
  exact hpow.trans_eq (upperFourthComplexNormFourth_eq_pairNormSq Y shell t)

/--
Pointwise Gram expansion of the ordered-pair polynomial.
-/
theorem upperFourthPairNormSq_eq_cosineSum
    (Y shell : ℕ) (t : ℝ) :
    ‖upperFourthPairSignal Y shell t‖ ^ 2 =
      ∑ P : UpperFourthPair Y shell,
        ∑ Q : UpperFourthPair Y shell,
          upperFourthPairWeight Y shell P *
            upperFourthPairWeight Y shell Q *
            Real.cos
              ((upperFourthPairFrequency Y shell P -
                  upperFourthPairFrequency Y shell Q) * t) := by
  let S := upperFourthPairSignal Y shell t
  have hnorm :
      ‖S‖ ^ 2 = (Complex.conj S * S).re := by
    have h := RCLike.conj_mul S
    have hre := congrArg Complex.re h
    simpa using hre.symm
  rw [hnorm]
  unfold S upperFourthPairSignal
  simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_exp,
    Complex.conj_I, Complex.conj_ofReal, Fintype.sum_mul_sum,
    Complex.sum_re]
  apply Fintype.sum_congr
  intro P
  apply Fintype.sum_congr
  intro Q
  rw [← Complex.exp_add]
  have harg :
      -Complex.I *
            (((upperFourthPairFrequency Y shell P * t : ℝ) : ℂ)) +
          Complex.I *
            (((upperFourthPairFrequency Y shell Q * t : ℝ) : ℂ))
        =
      (((upperFourthPairFrequency Y shell Q -
            upperFourthPairFrequency Y shell P) * t : ℝ) : ℂ) *
        Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [Real.cos_neg]
  congr 1
  ring

/-- Fourier kernel on the fixed local fourth-moment cell. -/
def upperFourthCellKernel (Y : ℕ) (ω : ℝ) : ℂ :=
  let B := upperBlockY Y
  ⨍ t in (B - 2)..(B + 2),
    Complex.exp (Complex.I * (ω * t))

/--
Literal signed pair-sum Gram energy for the fixed-fourth wavelet.
The translated Fourier phase is retained; no absolute-value majorant is used.
-/
def upperFourthPairSumGramEnergy (Y shell : ℕ) : ℝ :=
  ∑ P : UpperFourthPair Y shell,
    ∑ Q : UpperFourthPair Y shell,
      upperFourthPairWeight Y shell P *
        upperFourthPairWeight Y shell Q *
        (upperFourthCellKernel Y
          (upperFourthPairFrequency Y shell P -
            upperFourthPairFrequency Y shell Q)).re

/-- Squared l2 mass of the same signed fixed-fourth complex coefficients. -/
def upperFourthPairCoefficientSquareMass (Y shell : ℕ) : ℝ :=
  ∑ i : Fin (upperFourthWaveletPacket Y shell).n,
    (upperFourthComplexCoefficient Y shell i) ^ 2

/--
Safe complex Wick upper model.  Ordered pair permutations contribute the
factor two.  The downstream real-sine Wick model is sharper and is kept
separate.
-/
def upperFourthPairSumWickUpper (Y shell : ℕ) : ℝ :=
  2 * (upperFourthPairCoefficientSquareMass Y shell) ^ 2

/-- Signed centered pair-sum energy. Negative values are favorable. -/
def upperFourthCenteredPairSumEnergy (Y shell : ℕ) : ℝ :=
  upperFourthPairSumGramEnergy Y shell -
    upperFourthPairSumWickUpper Y shell

/--
Zero-side signed pair-sum logarithmic saving on exactly the local-reproduction
transition band.
-/
def CriticalHighShellCenteredPairSumLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthCenteredPairSumEnergy Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5)

/--
Finite expansion theorem target:
the fourth moment of the positive-frequency complex wavelet polynomial is
exactly its pair-sum Gram energy on the same local cell.
-/
def HighShellPairSumExpansionIdentity : Prop :=
  ∀ Y shell : ℕ,
    let B := upperBlockY Y
    (⨍ t in (B - 2)..(B + 2),
      ‖upperFourthComplexSignal Y shell t‖ ^ 4)
      =
    upperFourthPairSumGramEnergy Y shell

/--
Finite coefficient identification: absolute sine coefficients and their
square mass agree with the carrier used by the connected-fourth module.
-/
theorem upperFourthPairCoefficientSquareMass_eq
    (Y shell : ℕ) :
    upperFourthPairCoefficientSquareMass Y shell =
      upperFourthCoefficientSquareMass Y shell := by
  unfold upperFourthPairCoefficientSquareMass
    upperFourthCoefficientSquareMass upperFourthComplexCoefficient
  rfl

/--
Finite normalization target: the real-wavelet fourth moment is bounded by the
complex pair-sum Gram energy on the same local cell.
-/
def HighShellPairSumDominatesRealFourth : Prop :=
  ∀ Y shell : ℕ,
    upperShellFourthMoment Y shell ≤
      upperFourthPairSumGramEnergy Y shell

/--
Elementary absorption of the difference between the safe complex Wick upper
2 V^2 and the real-sine Wick model 3/4 V^2.
-/
def CriticalHighShellPairWickAbsorption : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    ∃ D : ℝ, 0 ≤ D ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        (5 / 4 : ℝ) *
            (C * (upperFourthLogWeight Y shell) ^ 2 /
              (1 + upperShellHeight Y shell)) ^ 2
          ≤
        D /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5)

/--
The finite pair-sum expansion implies domination of the actual real fourth
wavelet moment by the pair-sum Gram energy.
-/
theorem pairSumExpansion_to_dominatesRealFourth
    (hExp : HighShellPairSumExpansionIdentity) :
    HighShellPairSumDominatesRealFourth := by
  intro Y shell
  let B := upperBlockY Y
  have hleft : B - 2 ≤ B + 2 := by linarith
  have hRealCont :
      Continuous (fun t : ℝ =>
        |(upperFourthWaveletPacket Y shell).signal t| ^ 4) := by
    fun_prop [FinitePhasePacket.signal]
  have hComplexCont :
      Continuous (fun t : ℝ =>
        ‖upperFourthComplexSignal Y shell t‖ ^ 4) := by
    unfold upperFourthComplexSignal
    fun_prop
  have hInt :
      (∫ t in (B - 2)..(B + 2),
          |(upperFourthWaveletPacket Y shell).signal t| ^ 4)
        ≤
      ∫ t in (B - 2)..(B + 2),
          ‖upperFourthComplexSignal Y shell t‖ ^ 4 := by
    apply intervalIntegral.integral_mono_on hleft
      (hRealCont.intervalIntegrable _ _)
      (hComplexCont.intervalIntegrable _ _)
    intro t _
    exact upperFourthWaveletFourth_le_pairNormSq Y shell t
  have hAvg :
      (⨍ t in (B - 2)..(B + 2),
          |(upperFourthWaveletPacket Y shell).signal t| ^ 4)
        ≤
      ⨍ t in (B - 2)..(B + 2),
          ‖upperFourthComplexSignal Y shell t‖ ^ 4 := by
    rw [interval_average_eq_div, interval_average_eq_div]
    exact div_le_div_of_nonneg_right hInt (by positivity)
  unfold upperShellFourthMoment
  dsimp [B] at hAvg ⊢
  exact hAvg.trans_eq (hExp Y shell)

/--
The signed centered pair-sum law is sufficient for the real connected-fourth
leaf once the finite Gram normalization and classical square-mass layer are
supplied.  No further research input appears in this bridge.
-/
theorem centeredPairSum_to_fourthConnected
    (hDom : HighShellPairSumDominatesRealFourth)
    (hPair : CriticalHighShellCenteredPairSumLaw)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : CriticalHighShellPairWickAbsorption) :
    CriticalHighShellFourthConnectedLaw := by
  obtain ⟨C₁, hC₁, N₁, hPair⟩ := hPair
  obtain ⟨C₂, hC₂, N₂, hSq⟩ := hSq
  obtain ⟨D, hD, N₃, hAbs⟩ := hAbs C₂ hC₂
  refine ⟨C₁ + D, add_nonneg hC₁ hD, max N₁ (max N₂ N₃), ?_⟩
  intro Y shell hY hActive
  have hPair' := hPair Y shell ((le_max_left _ _).trans hY) hActive
  have hSq' := hSq Y shell
    ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  have hAbs' := hAbs Y shell
    ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  have hV :
      upperFourthPairCoefficientSquareMass Y shell ≤
        C₂ * (upperFourthLogWeight Y shell) ^ 2 /
          (1 + upperShellHeight Y shell) := by
    rw [upperFourthPairCoefficientSquareMass_eq]
    exact hSq'
  have hV2 :
      (5 / 4 : ℝ) *
          (upperFourthPairCoefficientSquareMass Y shell) ^ 2
        ≤
      D /
        ((1 + upperShellHeight Y shell) *
          (upperFourthLogWeight Y shell) ^ 5) := by
    have hsquare :
        (upperFourthPairCoefficientSquareMass Y shell) ^ 2 ≤
          (C₂ * (upperFourthLogWeight Y shell) ^ 2 /
            (1 + upperShellHeight Y shell)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    exact (mul_le_mul_of_nonneg_left hsquare (by norm_num)).trans hAbs'
  have hG :
      upperFourthPairSumGramEnergy Y shell ≤
        upperFourthPairSumWickUpper Y shell +
          C₁ /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 5) := by
    unfold upperFourthCenteredPairSumEnergy at hPair'
    linarith
  have hM := (hDom Y shell).trans hG
  unfold upperFourthConnectedError upperFourthWickModel
    upperFourthPairSumWickUpper at *
  rw [upperFourthPairCoefficientSquareMass_eq] at hM hV2
  calc
    upperShellFourthMoment Y shell -
        (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2
      ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 5) +
        (5 / 4 : ℝ) *
          (upperFourthCoefficientSquareMass Y shell) ^ 2 := by
            linarith
    _ ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 5) +
        D /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 5) :=
      add_le_add_left hV2 _
    _ =
        (C₁ + D) /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 5) := by ring

/--
Compatibility predicate for the complete finite normalization bridge.
-/
def PairSumToRealFourthConnectedBridge : Prop :=
  HighShellPairSumDominatesRealFourth ∧
    CriticalHighShellPairWickAbsorption

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
