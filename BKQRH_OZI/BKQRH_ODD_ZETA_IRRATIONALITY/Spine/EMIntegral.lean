import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMBernoulli
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskCertificate

/-!
The integral form of Euler–Maclaurin at cutoff 16 suffices for the
numerical remainder bound. Only the exact identity remains an input.
-/

noncomputable section
namespace BKQ
open MeasureTheory Set

def emIntegrand (w : ℂ) (x : ℝ) : ℂ :=
  (emB12 (Int.fract x) : ℂ) * (x : ℂ) ^ (-w - 12 : ℂ)

def emIntegral (w : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 16, emIntegrand w x

def EM12Identity : Prop :=
  ∀ w : ℂ, -1 ≤ w.re → 12 ≤ ‖w - 1‖ →
    riemannZeta w - diskEM w =
      -(emRising w 12 / ((12 : ℕ).factorial : ℂ)) * emIntegral w

theorem emIntegrand_bound (w : ℂ) (hw : -1 ≤ w.re)
    (x : ℝ) (hx : 16 < x) :
    ‖emIntegrand w x‖ ≤ (1 / 3 : ℝ) * x ^ (-11 : ℝ) := by
  have hb := emB12_bound (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hp : (0 : ℝ) < x := by linarith
  have he : (-w - 12 : ℂ).re ≤ -11 := by
    rw [Complex.sub_re, Complex.neg_re]
    norm_num
    linarith
  rw [emIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]
  exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) he)
    (Real.rpow_nonneg hp.le _) (by norm_num)

theorem emIntegral_bound (w : ℂ) (hw : -1 ≤ w.re) :
    ‖emIntegral w‖ ≤ (1 / 3 : ℝ) * ((16 : ℝ)^10)⁻¹ / 10 := by
  have ht : IntegrableOn (fun x : ℝ => x ^ (-11 : ℝ)) (Ioi 16) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hg : Integrable (fun x : ℝ => (1 / 3 : ℝ) * x ^ (-11 : ℝ))
      (volume.restrict (Ioi 16)) :=
    (show Integrable (fun x : ℝ => x ^ (-11 : ℝ)) (volume.restrict (Ioi 16)) from ht).const_mul _
  have hd : ∀ᵐ x ∂volume.restrict (Ioi (16 : ℝ)),
      ‖emIntegrand w x‖ ≤ (1 / 3 : ℝ) * x ^ (-11 : ℝ) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall fun x hx => emIntegrand_bound w hw x hx
  unfold emIntegral
  refine (norm_integral_le_of_norm_le hg hd).trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-11 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 16), show (-11 : ℝ) + 1 = -((10 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_natCast]
  norm_num

theorem em12Estimate_of_identity (h : EM12Identity) : EM12Estimate := by
  intro w hw hd
  rw [h w hw hd, norm_mul, norm_neg, norm_div, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (emIntegral_bound w hw)
    (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))).trans ?_
  have hconst : (1 / ((12 : ℕ).factorial : ℝ)) * ((1 / 3 : ℝ) * ((16 : ℝ)^10)⁻¹ / 10)
      ≤ (4 * 256 : ℝ) / (96^12 * 10) := by norm_num [Nat.factorial]
  have hscaled := mul_le_mul_of_nonneg_left hconst (norm_nonneg (emRising w 12))
  convert hscaled using 1 <;> ring

end BKQ
end
