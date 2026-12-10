import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellPairSumEnergy_uncompiled
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory intervalIntegral

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

theorem intervalAverage_const_mul_real
    (a b c : ℝ) (f : ℝ → ℝ) :
    (⨍ t in a..b, c * f t) =
      c * (⨍ t in a..b, f t) := by
  simp [interval_average_eq_div, intervalIntegral.integral_const_mul]
  ring

theorem intervalAverage_fintypeSum_real
    {ι : Type*} [Fintype ι]
    (a b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    (⨍ t in a..b, ∑ i, f i t) =
      ∑ i, (⨍ t in a..b, f i t) := by
  rw [interval_average_eq_div]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [interval_average_eq_div]
    rw [Finset.sum_div]
  · intro i _
    exact (hf i).intervalIntegrable _ _

/--
The centered length-four Fourier average is exactly sinc(2 omega).
-/
theorem centeredFourthCellAverage (ω : ℝ) :
    (⨍ u in (-2 : ℝ)..2,
      Complex.exp (Complex.I * (ω * u)))
      =
    (Real.sinc (2 * ω) : ℂ) := by
  rw [interval_average_eq]
  have hlen : (2 : ℝ) - (-2) = 4 := by norm_num
  rw [hlen]
  by_cases hω : ω = 0
  · subst ω
    simp
  · have hscale :=
      intervalIntegral.mul_integral_comp_mul_left
        (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
        ω (a := (-2 : ℝ)) (b := 2)
    have hsinc := integral_exp_mul_I_eq_sinc (2 * ω)
    have hbounds :
        ω * (-2 : ℝ) = -(2 * ω) ∧
        ω * (2 : ℝ) = 2 * ω := by
      constructor <;> ring
    rw [hbounds.1, hbounds.2, hsinc] at hscale
    have hrecast :
        (ω : ℂ) *
            (∫ u in (-2 : ℝ)..2,
              Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I))
          =
        (4 * ω * Real.sinc (2 * ω) : ℝ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hscale
    have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    have hintegral :
        (∫ u in (-2 : ℝ)..2,
          Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I))
        =
        (4 * Real.sinc (2 * ω) : ℝ) := by
      apply (mul_left_cancel₀ hωc)
      calc
        (ω : ℂ) *
            (∫ u in (-2 : ℝ)..2,
              Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I))
          = (4 * ω * Real.sinc (2 * ω) : ℝ) := hrecast
        _ = (ω : ℂ) * (4 * Real.sinc (2 * ω) : ℝ) := by
          push_cast
          ring
    have hfun :
        (fun u : ℝ => Complex.exp (Complex.I * (ω * u))) =
        (fun u : ℝ =>
          Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I)) := by
      funext u
      congr 1
      push_cast
      ring
    rw [hfun, hintegral]
    norm_num
    ring

/--
Exact translated kernel on the WA07 local fourth-moment cell:
K_B(omega)=exp(i B omega) sinc(2 omega).
-/
theorem upperFourthCellKernel_eq
    (Y : ℕ) (ω : ℝ) :
    upperFourthCellKernel Y ω =
      Complex.exp
          (Complex.I * (ω * upperBlockY Y)) *
        (Real.sinc (2 * ω) : ℂ) := by
  unfold upperFourthCellKernel
  dsimp
  rw [interval_average_eq]
  have hlen :
      (upperBlockY Y + 2) - (upperBlockY Y - 2) = 4 := by ring
  rw [hlen]
  have hshift :=
    intervalIntegral.integral_comp_add_right
      (fun t : ℝ =>
        Complex.exp (Complex.I * (ω * t)))
      (upperBlockY Y)
      (a := (-2 : ℝ)) (b := 2)
  have hleft : (-2 : ℝ) + upperBlockY Y = upperBlockY Y - 2 := by ring
  have hright : (2 : ℝ) + upperBlockY Y = upperBlockY Y + 2 := by ring
  rw [hleft, hright] at hshift
  rw [← hshift]
  have hfactor :
      (fun u : ℝ =>
        Complex.exp
          (Complex.I * (ω * (u + upperBlockY Y)))) =
      (fun u : ℝ =>
        Complex.exp
            (Complex.I * (ω * upperBlockY Y)) *
          Complex.exp (Complex.I * (ω * u))) := by
    funext u
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, intervalIntegral.integral_const_mul,
    ← interval_average_eq]
  rw [centeredFourthCellAverage]
  rfl

/-- The averaged cosine is exactly the real part of the complex cell kernel. -/
theorem upperFourthCellAverage_cos_eq_kernel_re
    (Y : ℕ) (ω : ℝ) :
    (⨍ t in (upperBlockY Y - 2)..(upperBlockY Y + 2),
      Real.cos (ω * t))
      =
    (upperFourthCellKernel Y ω).re := by
  unfold upperFourthCellKernel
  rw [interval_average_eq, interval_average_eq]
  have hint :
      IntervalIntegrable
        (fun t : ℝ => Complex.exp (Complex.I * (ω * t)))
        volume (upperBlockY Y - 2) (upperBlockY Y + 2) := by
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral_re hint]
  simp only [Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have harg :
      Complex.I * (((ω * t : ℝ) : ℂ)) =
        (((ω * t : ℝ) : ℂ)) * Complex.I := by ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Real part of the exact kernel: the arithmetic center phase times sinc. -/
theorem upperFourthCellKernel_re_eq
    (Y : ℕ) (ω : ℝ) :
    (upperFourthCellKernel Y ω).re =
      Real.cos (ω * upperBlockY Y) * Real.sinc (2 * ω) := by
  rw [upperFourthCellKernel_eq]
  simp [Complex.exp_ofReal_mul_I_re]
  ring


/--
The finite fourth-pair expansion is exact for every canonical bandlimited
wavelet packet.
-/
theorem highShellPairSumExpansionIdentity :
    HighShellPairSumExpansionIdentity := by
  intro Y shell
  let B := upperBlockY Y
  calc
    (⨍ t in (B - 2)..(B + 2),
        ‖upperFourthComplexSignal Y shell t‖ ^ 4)
      =
      (⨍ t in (B - 2)..(B + 2),
        ‖upperFourthPairSignal Y shell t‖ ^ 2) := by
          apply intervalAverage_congr_codiscreteWithin
          exact Filter.EventuallyEq.of_forall fun t => by
            exact upperFourthComplexNormFourth_eq_pairNormSq Y shell t
    _ =
      (⨍ t in (B - 2)..(B + 2),
        ∑ P : UpperFourthPair Y shell,
          ∑ Q : UpperFourthPair Y shell,
            upperFourthPairWeight Y shell P *
              upperFourthPairWeight Y shell Q *
              Real.cos
                ((upperFourthPairFrequency Y shell P -
                    upperFourthPairFrequency Y shell Q) * t)) := by
          apply intervalAverage_congr_codiscreteWithin
          exact Filter.EventuallyEq.of_forall fun t => by
            exact upperFourthPairNormSq_eq_cosineSum Y shell t
    _ =
      ∑ P : UpperFourthPair Y shell,
        ∑ Q : UpperFourthPair Y shell,
          upperFourthPairWeight Y shell P *
            upperFourthPairWeight Y shell Q *
            (⨍ t in (B - 2)..(B + 2),
              Real.cos
                ((upperFourthPairFrequency Y shell P -
                    upperFourthPairFrequency Y shell Q) * t)) := by
          rw [intervalAverage_fintypeSum_real]
          · apply Fintype.sum_congr
            intro P
            rw [intervalAverage_fintypeSum_real]
            · apply Fintype.sum_congr
              intro Q
              rw [intervalAverage_const_mul_real]
            · intro Q
              fun_prop
          · intro P
            fun_prop
    _ =
      upperFourthPairSumGramEnergy Y shell := by
        unfold upperFourthPairSumGramEnergy
        apply Fintype.sum_congr
        intro P
        apply Fintype.sum_congr
        intro Q
        rw [show B = upperBlockY Y by rfl]
        rw [upperFourthCellAverage_cos_eq_kernel_re]

/-- The actual real fourth wavelet is theoremically dominated by pair energy. -/
theorem highShellPairSumDominatesRealFourth :
    HighShellPairSumDominatesRealFourth :=
  pairSumExpansion_to_dominatesRealFourth
    highShellPairSumExpansionIdentity

/--
Once the classical square-mass estimate and elementary Wick absorption are
available, the only research input needed for the real connected fourth leaf
is the signed centered pair-sum law.
-/
theorem centeredPairSumLaw_to_fourthConnected
    (hPair : CriticalHighShellCenteredPairSumLaw)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : CriticalHighShellPairWickAbsorption) :
    CriticalHighShellFourthConnectedLaw :=
  centeredPairSum_to_fourthConnected
    highShellPairSumDominatesRealFourth hPair hSq hAbs

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
