import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellPairSumEnergy_uncompiled
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory intervalIntegral

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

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

/-- Real part of the exact kernel: the arithmetic center phase times sinc. -/
theorem upperFourthCellKernel_re_eq
    (Y : ℕ) (ω : ℝ) :
    (upperFourthCellKernel Y ω).re =
      Real.cos (ω * upperBlockY Y) * Real.sinc (2 * ω) := by
  rw [upperFourthCellKernel_eq]
  simp [Complex.exp_ofReal_mul_I_re]
  ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
