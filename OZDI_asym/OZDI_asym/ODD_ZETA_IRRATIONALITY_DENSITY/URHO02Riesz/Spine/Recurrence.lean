import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Samples
import Mathlib.Analysis.Calculus.LogDeriv

/-!
The degree and the shifts of the actual completed field determine the
archimedean part of every adjacent sample. The constant logarithmic
derivative of the conductor disappears in the subtraction.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter GrandReadout GrandReadout.Completed Infrastructure WX02.ClassTest
open scoped Topology

theorem gamma_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gammaℝ z := by
  have hi : DifferentiableAt ℂ (Complex.Gammaℝ)⁻¹ z :=
    Complex.differentiable_Gammaℝ_inv z
  have h := hi.inv (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz))
  simpa only [inv_inv] using h

theorem gamma_slope_step {z : ℂ} (hz : 0 < z.re) :
    logDeriv Complex.Gammaℝ (z + 2) = logDeriv Complex.Gammaℝ z + 1 / z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  let c : ℂ := (2 : ℂ)⁻¹ * (Real.pi : ℂ)⁻¹
  have hc : c ≠ 0 :=
    mul_ne_zero (inv_ne_zero two_ne_zero)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have he : (fun w : ℂ => Complex.Gammaℝ (w + 2)) =ᶠ[𝓝 z]
      fun w => (Complex.Gammaℝ w * w) * c := by
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (show z ∈ ({0}ᶜ : Set ℂ) from hn)] with w hw
    rw [Complex.Gammaℝ_add_two (show w ≠ 0 from hw), div_eq_mul_inv, div_eq_mul_inv]
    unfold c
    ring
  have ht := (logDeriv_congr_nhds he).eq_of_nhds
  rw [logDeriv_mul_const (f := fun w => Complex.Gammaℝ w * w) z c hc,
    logDeriv_mul (f := Complex.Gammaℝ) (g := fun w => w) z (Complex.Gammaℝ_ne_zero_of_re_pos hz)
      hn (gamma_diff hz) differentiableAt_id, logDeriv_id'] at ht
  rw [logDeriv_apply, deriv_comp_add_const] at ht
  exact ht

variable {K : Type} [Field K] [NumberField K] (F : FieldCompletion K)

theorem factor_slope {s : ℂ} (hs : 1 < s.re) :
    logDeriv F.object.factor s = 1 / (s - 1) + (F.gamma.scale : ℂ) +
      ∑ k, logDeriv Complex.Gammaℝ (s + F.gamma.shift k) := by
  have hp : 0 < s.re := zero_lt_one.trans hs
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr fun h => by simp [h] at hs
  have hd : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id' s).sub_const _
  have he : HasDerivAt (exponential F.gamma)
      (exponential F.gamma s * (F.gamma.scale : ℂ)) s := by
    change HasDerivAt (fun z : ℂ => Complex.exp ((F.gamma.scale : ℂ) * (z - 1/2)))
      (Complex.exp ((F.gamma.scale : ℂ) * (s - 1/2)) * (F.gamma.scale : ℂ)) s
    simpa only [mul_one] using!
      ((((hasDerivAt_id' s).sub_const (1/2 : ℂ)).const_mul (F.gamma.scale : ℂ)).cexp)
  have he0 : exponential F.gamma s ≠ 0 := Complex.exp_ne_zero _
  let g (i : Fin F.gamma.degree) (z : ℂ) := Complex.Gammaℝ (z + F.gamma.shift i)
  have hpos (i) : 0 < (s + F.gamma.shift i).re := by
    rw [Complex.add_re]
    exact add_pos_of_pos_of_nonneg hp (F.shifts i)
  have hl (i) : DifferentiableAt ℂ (g i) s :=
    (gamma_diff (hpos i)).comp s (differentiableAt_id.add_const _)
  have hg : DifferentiableAt ℂ (gammaProd F.gamma) s := by
    change DifferentiableAt ℂ (fun z => ∏ i, g i z) s
    exact DifferentiableAt.fun_finsetProd (fun i _ => hl i)
  have hlog : logDeriv (gammaProd F.gamma) s =
      ∑ k, logDeriv Complex.Gammaℝ (s + F.gamma.shift k) := by
    change logDeriv (fun z => ∏ i, g i z) s = _
    rw [logDeriv_prod (f := g) (s := Finset.univ) (x := s)
      (fun i _ => Complex.Gammaℝ_ne_zero_of_re_pos (hpos i)) (fun i _ => hl i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, logDeriv_apply, deriv_comp_add_const]
  change logDeriv (fun z => (z-1) * exponential F.gamma z * gammaProd F.gamma z) s = _
  rw [logDeriv_mul (f := fun z => (z-1) * exponential F.gamma z) (g := gammaProd F.gamma)
    s (mul_ne_zero hn he0) (gammaProd_ne_zero F.shifts hp)
    (hd.differentiableAt.mul he.differentiableAt) hg, hlog]
  rw [logDeriv_mul (f := fun z => z-1) (g := exponential F.gamma) s hn he0
    hd.differentiableAt he.differentiableAt, logDeriv_apply, logDeriv_apply,
    hd.deriv, he.deriv, mul_comm (exponential F.gamma s), mul_div_cancel_right₀ _ he0]

theorem arch_difference (j : ℕ) :
    archSlope F j - archSlope F (j+1) =
      (1 / (samplePoint j - 1) - 1 / (samplePoint j + 1) -
        ∑ k, 1 / (samplePoint j + F.gamma.shift k)).re := by
  change (logDeriv F.object.factor (samplePoint j)).re -
    (logDeriv F.object.factor (samplePoint (j+1))).re = _
  have hs : samplePoint (j+1) = samplePoint j + 2 := by
    simp only [samplePoint, Nat.cast_add, Nat.cast_one]
    ring
  have he (k) : logDeriv Complex.Gammaℝ (samplePoint (j+1) + F.gamma.shift k) =
      logDeriv Complex.Gammaℝ (samplePoint j + F.gamma.shift k) +
      1 / (samplePoint j + F.gamma.shift k) := by
    rw [hs, add_right_comm, gamma_slope_step]
    rw [Complex.add_re]
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans (samplePoint_right j)) (F.shifts k)
  rw [← Complex.sub_re, factor_slope F (samplePoint_right j),
    factor_slope F (samplePoint_right (j+1))]
  simp_rw [he]
  rw [Finset.sum_add_distrib, hs, show samplePoint j + 2 - 1 = samplePoint j + 1 by ring]
  congr 1
  ring

/-- The sampled formula for the moments before dividing by s(s+1).
The prime coefficients and zero multiplicities refer to one completion. -/
theorem paired_sample (ho : F.object.OrderBound) (j : ℕ) :
    (∑' n : ℕ, pairedLambda K n / (n : ℝ) ^ degreeAt j) =
      (1 / (samplePoint j - 1) - 1 / (samplePoint j + 1) -
        ∑ k, 1 / (samplePoint j + F.gamma.shift k)).re -
      ∑' i, (F.object.completion.pole j i - F.object.completion.pole (j+1) i) := by
  have hz : (∑' i, (F.object.completion.pole j i - F.object.completion.pole (j+1) i)) =
      archSlope F j - archSlope F (j+1) - (primeSlope F j - primeSlope F (j+1)) :=
    (adjacent_zero_sum F ho j).tsum_eq
  rw [(adjacent_prime_sum F j).tsum_eq, ← arch_difference F j, hz, sub_sub_cancel]

end Secondgen.Admission.OddURH.O02Riesz

end
