import MasterPackage.IndependentGeneralWedgeCore_uncompiled
import Mathlib.Analysis.Calculus.Deriv.Star

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology Interval ComplexConjugate

namespace MasterPackage.IndependentGeneralWedge

def horizontalSym (g : ℂ → ℂ) (h : ℝ) (z : ℂ) : ℂ :=
  (g (z + (h : ℂ) * Complex.I) +
    conj (g (conj z + (h : ℂ) * Complex.I))) / 2

theorem horizontalSym_differentiableOn (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g halfPlane) (h : ℝ) :
    DifferentiableOn ℂ (horizontalSym g h) halfPlane := by
  let f : ℂ → ℂ := fun z => g (z + (h : ℂ) * Complex.I)
  have hf : DifferentiableOn ℂ f halfPlane := by
    exact hg.comp (by fun_prop) (fun z hz => by
      change (1/2 : ℝ) < z.re at hz
      change (1/2 : ℝ) < (z + (h : ℂ) * Complex.I).re
      simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, zero_sub, neg_zero, add_zero] using hz)
  have hfc : DifferentiableOn ℂ (conj ∘ f ∘ conj) halfPlane := by
    intro z hz
    have hz' : conj z ∈ halfPlane := by simpa [halfPlane] using hz
    have hd := (hf (conj z) hz').differentiableAt
      (halfPlane_open.mem_nhds hz')
    exact (differentiableAt_conj_conj_iff.mpr hd).differentiableWithinAt
  change DifferentiableOn ℂ (fun z => (f z + (conj ∘ f ∘ conj) z) / 2) halfPlane
  exact (hf.add hfc).div_const 2

theorem horizontalSym_real (g : ℂ → ℂ) (h x : ℝ) :
    (horizontalSym g h (x : ℂ)).im = 0 := by
  unfold horizontalSym
  rw [Complex.div_im]
  simp

theorem horizontalSym_re (g : ℂ → ℂ) (h x t : ℝ) :
    (horizontalSym g h (Complex.mk x t)).re =
      ((g (Complex.mk x (t + h))).re +
        (g (Complex.mk x (-t + h))).re) / 2 := by
  have he : Complex.mk x t + (h : ℂ) * Complex.I =
      Complex.mk x (t + h) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hc : conj (Complex.mk x t) + (h : ℂ) * Complex.I =
      Complex.mk x (-t + h) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  unfold horizontalSym
  rw [he, hc, Complex.div_re]
  simp <;> ring

theorem shifted_abs_integral_le (u : ℝ → ℝ) (hu : Continuous u)
    (R T h : ℝ) (hR : 0 ≤ R) (hT : R + |h| ≤ T) :
    (∫ t in Icc (-R) R, |u (t + h)|) ≤
      ∫ t in Icc (-T) T, |u t| := by
  have hRR : -R ≤ R := by linarith
  have hshift : -R + h ≤ R + h := by linarith
  have he : (∫ t in Icc (-R) R, |u (t + h)|) =
      ∫ t in Icc (-R + h) (R + h), |u t| := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hRR,
      ← intervalIntegral.integral_of_le hshift,
      intervalIntegral.integral_comp_add_right (fun t => |u t|) h]
  rw [he]
  apply setIntegral_mono_set
    (hu.abs.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall (fun t => abs_nonneg (u t)))
  have hsub : Icc (-R + h) (R + h) ⊆ Icc (-T) T := by
    intro t ht
    exact ⟨by linarith [ht.1, neg_le_abs h],
      by linarith [ht.2, le_abs_self h]⟩
  exact hsub.eventuallyLE

theorem reflected_abs_integral_eq (u : ℝ → ℝ) (R h : ℝ) (hR : 0 ≤ R) :
    (∫ t in Icc (-R) R, |u (-t + h)|) =
      ∫ t in Icc (-R) R, |u (t + h)| := by
  have hRR : -R ≤ R := by linarith
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hRR,
    ← intervalIntegral.integral_of_le hRR]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg
      (f := fun t => |u (t + h)|) (a := -R) (b := R))

theorem HORIZONTAL_SYM_VERTICAL_NORM_LE
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g halfPlane)
    (x R T h : ℝ) (hx : (1/2 : ℝ) < x) (hR : 0 ≤ R)
    (hT : R + |h| ≤ T) :
    verticalNorm (horizontalSym g h) x R ≤ verticalNorm g x T := by
  let u : ℝ → ℝ := fun t => (g (Complex.mk x t)).re
  have hu0 : Continuous (fun t : ℝ => g (Complex.mk x t)) :=
    hg.continuousOn.comp_continuous (continuous_mk_const_re x) (fun _ => hx)
  have hu : Continuous u := by
    dsimp [u]
    exact Complex.continuous_re.comp hu0
  have hi : IntegrableOn (fun t => |u (t + h)|) (Icc (-R) R) :=
    (hu.comp (by fun_prop : Continuous (fun t : ℝ => t + h))).abs.continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun t => |u (-t + h)|) (Icc (-R) R) :=
    (hu.comp (by fun_prop : Continuous (fun t : ℝ => -t + h))).abs.continuousOn.integrableOn_Icc
  have hs : IntegrableOn
      (fun t => |(horizontalSym g h (Complex.mk x t)).re|) (Icc (-R) R) := by
    have hc : Continuous (fun t : ℝ => horizontalSym g h (Complex.mk x t)) :=
      (horizontalSym_differentiableOn g hg h).continuousOn.comp_continuous
        (continuous_mk_const_re x) (fun _ => hx)
    exact (Complex.continuous_re.comp hc).abs.continuousOn.integrableOn_Icc
  unfold verticalNorm
  calc
    _ ≤ ∫ t in Icc (-R) R, (|u (t + h)| + |u (-t + h)|) / 2 := by
      apply integral_mono hs ((hi.add hj).div_const 2)
      intro t
      change |(horizontalSym g h (Complex.mk x t)).re| ≤
        (|(g (Complex.mk x (t + h))).re| +
          |(g (Complex.mk x (-t + h))).re|) / 2
      rw [horizontalSym_re, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ = ∫ t in Icc (-R) R, |u (t + h)| := by
      rw [integral_div, integral_add hi hj,
        reflected_abs_integral_eq u R h hR]
      ring
    _ ≤ _ := shifted_abs_integral_le u hu R T h hR hT

theorem REAL_PART_FROM_VERTICAL_L1
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g halfPlane)
    (x R T h M : ℝ) (hR : 0 < R) (hx : (1/2 : ℝ) < x - R)
    (hT : R + |h| ≤ T) (hM : 0 < M)
    (hv : ∀ a ∈ Icc (x - R) (x + R), verticalNorm g a T ≤ M) :
    |(g (Complex.mk x h)).re| ≤ 32 * M / R := by
  have hr : 0 < R / 2 := by positivity
  have hrR : R / 2 < R := by linarith
  have hs := disk_bound_of_verticalNorm (horizontalSym g h)
    (horizontalSym_differentiableOn g hg h)
    (fun a _ => horizontalSym_real g h a)
    x R (R / 2) M hr hrR hx hM
    (fun a ha => (HORIZONTAL_SYM_VERTICAL_NORM_LE g hg a R T h
      (hx.trans_le ha.1) hR.le hT).trans (hv a ha))
    (x : ℂ) (mem_closedBall_self hr.le)
  have hre : (horizontalSym g h (x : ℂ)).re =
      (g (Complex.mk x h)).re := by
    have hh := horizontalSym_re g h x 0
    simpa [Complex.mk_eq_add_mul_I] using hh
  rw [← hre]
  calc
    _ ≤ ‖horizontalSym g h (x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hs
    _ = _ := by field_simp [hR.ne'] <;> ring

end MasterPackage.IndependentGeneralWedge
