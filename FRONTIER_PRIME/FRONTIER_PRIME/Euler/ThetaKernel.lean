import FRONTIER_PRIME.Euler.DedekindMoments
import FRONTIER_PRIME.Euler.KernelMoments
import FRONTIER_PRIME.Euler.KernelAverage

/-! Separate one archimedean place to give the Dedekind exponential
moment a nonnegative measurable density on the real line. -/

namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]

local instance theta_sFinite (r c : ℕ) (δ : ℝ) :
    SFinite (idealGammaMeasure K r c δ) :=
  (Classical.choose_spec (dedekind_moments K r c δ)).1

noncomputable def thetaKernel (r c : ℕ) (δ : ℝ) : ℝ → ℝ :=
  if r = 0 then
    averageKernel (gammaKernel 1)
      (idealGammaMeasure K 0 (c - 1) (δ - 2 * Real.log (2 * Real.pi)))
  else
    averageKernel (gammaKernel (1 / 2))
      (idealGammaMeasure K (r - 1) c (δ - Real.log Real.pi))

theorem thetaKernel_measurable (r c : ℕ) (δ : ℝ) :
    Measurable (thetaKernel K r c δ) := by
  unfold thetaKernel
  split
  · exact average_kernel_measurable _ (kernel_measurable 1)
  · exact average_kernel_measurable _ (kernel_measurable (1 / 2))

theorem thetaKernel_nonneg (r c : ℕ) (δ t : ℝ) : 0 ≤ thetaKernel K r c δ t := by
  unfold thetaKernel
  split
  · exact average_kernel_nonneg _ (kernel_nonneg one_pos) t
  · exact average_kernel_nonneg _ (kernel_nonneg (b := 1 / 2) (by norm_num)) t

private theorem averaged_gamma_moment (r c : ℕ) (δ : ℝ) {b : ℝ} (hb : 0 < b)
    {x : ℝ} (hx : 2 ≤ x) :
    Integrable (fun t => averageKernel (gammaKernel b) (idealGammaMeasure K r c δ) t *
      Real.exp (x * t)) ∧
    ((∫ t, averageKernel (gammaKernel b) (idealGammaMeasure K r c δ) t *
      Real.exp (x * t) : ℝ) : ℂ) =
        Complex.Gamma (((b * x : ℝ) : ℂ)) * dedekindMoment K r c δ x := by
  obtain ⟨hk, hγ⟩ := kernel_moment hb hx
  obtain ⟨hi, hμ⟩ := idealGamma_spec K r c δ x hx
  obtain ⟨hi', he⟩ := average_kernel_moment (kernel_measurable b) hk hi
  refine ⟨hi', ?_⟩
  rw [he, Complex.ofReal_mul, hγ, hμ]

theorem thetaKernel_moment (r c : ℕ) (δ : ℝ) (hs : 0 < r + 2 * c)
    (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t => thetaKernel K r c δ t * Real.exp (x * t)) ∧
    ((∫ t, thetaKernel K r c δ t * Real.exp (x * t) : ℝ) : ℂ) =
      dedekindMoment K r c δ x := by
  cases r with
  | zero =>
    cases c with
    | zero => omega
    | succ c =>
      rw [thetaKernel, if_pos rfl, Nat.succ_sub_one]
      obtain ⟨hi, he⟩ := averaged_gamma_moment K 0 c
        (δ - 2 * Real.log (2 * Real.pi)) one_pos hx
      refine ⟨hi, he.trans ?_⟩
      have ha : archExponent 0 c (δ - 2 * Real.log (2 * Real.pi)) =
          archExponent 0 (c + 1) δ := by
        unfold archExponent
        push_cast
        ring
      unfold dedekindMoment
      rw [one_mul, ha, pow_succ]
      ring
  | succ r =>
    rw [thetaKernel, if_neg (Nat.succ_ne_zero r), Nat.succ_sub_one]
    obtain ⟨hi, he⟩ := averaged_gamma_moment K r c (δ - Real.log Real.pi)
      (b := 1 / 2) (by norm_num) hx
    refine ⟨hi, he.trans ?_⟩
    have ha : archExponent r c (δ - Real.log Real.pi) = archExponent (r + 1) c δ := by
      unfold archExponent
      push_cast
      ring
    have half : (((1 / 2 : ℝ) * x : ℝ) : ℂ) = (x : ℂ) / 2 := by
      push_cast
      ring
    unfold dedekindMoment
    rw [half, ha, pow_succ]
    ring

end FrontierPrime.Expanded
