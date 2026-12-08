import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology Interval

namespace MasterPackage.IndependentGeneralWedge

def halfPlane : Set ℂ := {z | (1/2 : ℝ) < z.re}

theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem continuous_mk_const_re (x : ℝ) :
    Continuous (fun t : ℝ => Complex.mk x t) := by
  have h : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  simpa only [Complex.mk_eq_add_mul_I] using h

def verticalNorm (g : ℂ → ℂ) (x T : ℝ) : ℝ :=
  ∫ t in Icc (-T) T, |(g (Complex.mk x t)).re|

theorem wedge_im (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g halfPlane)
    (hreal : ∀ x : ℝ, (1/2 : ℝ) < x → (g (x : ℂ)).im = 0)
    (c : ℝ) (hc : (1/2 : ℝ) < c) (z : ℂ) (hz : z ∈ halfPlane) :
    (Complex.wedgeIntegral (c : ℂ) z g).im =
      ∫ t in (0 : ℝ)..z.im, (g (Complex.mk z.re t)).re := by
  have hz' : (1/2 : ℝ) < z.re := hz
  have hh : ContinuousOn (fun x : ℝ => g (x : ℂ)) (uIcc c z.re) := by
    apply hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
    intro x hx
    change (1/2 : ℝ) < x
    exact (lt_min hc hz').trans_le hx.1
  have hv : ContinuousOn (fun y : ℝ => g (Complex.mk z.re y))
      (uIcc 0 z.im) := by
    exact hg.continuousOn.comp
      (s := uIcc (0 : ℝ) z.im)
      (continuous_mk_const_re z.re).continuousOn
      (fun _ _ => hz')
  have hhInt : IntervalIntegrable (fun x : ℝ => g (x : ℂ)) volume c z.re :=
    hh.intervalIntegrable
  have hvInt : IntervalIntegrable (fun y : ℝ => g (Complex.mk z.re y))
      volume 0 z.im := hv.intervalIntegrable
  have hi : (∫ x in c..z.re, g (x : ℂ)).im = 0 := by
    have he := Complex.imCLM.intervalIntegral_comp_comm hhInt
    change (∫ x in c..z.re, (g (x : ℂ)).im) =
      (∫ x in c..z.re, g (x : ℂ)).im at he
    rw [← he]
    calc
      _ = ∫ _x in c..z.re, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hreal x ((lt_min hc hz').trans_le hx.1)
      _ = 0 := by simp
  have hr := Complex.reCLM.intervalIntegral_comp_comm hvInt
  change (∫ y in (0 : ℝ)..z.im, (g (Complex.mk z.re y)).re) =
    (∫ y in (0 : ℝ)..z.im, g (Complex.mk z.re y)).re at hr
  unfold Complex.wedgeIntegral
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
    zero_mul, add_zero, smul_eq_mul, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  simp only [← Complex.mk_eq_add_mul_I, hi, zero_add]
  exact hr.symm

theorem wedge_im_abs_le_verticalNorm (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g halfPlane)
    (hreal : ∀ x : ℝ, (1/2 : ℝ) < x → (g (x : ℂ)).im = 0)
    (c : ℝ) (hc : (1/2 : ℝ) < c) (z : ℂ) (hz : z ∈ halfPlane)
    (T : ℝ) (_hT : 0 ≤ T) (ht : |z.im| ≤ T) :
    |(Complex.wedgeIntegral (c : ℂ) z g).im| ≤ verticalNorm g z.re T := by
  rw [wedge_im g hg hreal c hc z hz]
  let f : ℝ → ℝ := fun t => (g (Complex.mk z.re t)).re
  have hcont : Continuous f := by
    have h : Continuous (fun t : ℝ => g (Complex.mk z.re t)) := by
      exact hg.continuousOn.comp_continuous
        (continuous_mk_const_re z.re) (fun _ => hz)
    exact Complex.continuous_re.comp h
  have hint : IntegrableOn (fun t => |f t|) (Icc (-T) T) :=
    hcont.abs.continuousOn.integrableOn_compact isCompact_Icc
  have hsub : uIoc (0 : ℝ) z.im ⊆ Icc (-T) T := by
    intro t h
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rcases Set.mem_uIoc.mp h with h | h <;> constructor <;> linarith [h.1, h.2]
  change |∫ t in (0 : ℝ)..z.im, f t| ≤ ∫ t in Icc (-T) T, |f t|
  calc
    _ ≤ ∫ t in uIoc (0 : ℝ) z.im, |f t| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc
          (f := f) (a := (0 : ℝ)) (b := z.im) (μ := volume))
    _ ≤ _ := setIntegral_mono_set hint
      (Filter.Eventually.of_forall (fun t => abs_nonneg (f t))) hsub.eventuallyLE

theorem disk_bound_of_verticalNorm (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g halfPlane)
    (hreal : ∀ x : ℝ, (1/2 : ℝ) < x → (g (x : ℂ)).im = 0)
    (c R r M : ℝ) (hr : 0 < r) (hrR : r < R)
    (hc : (1/2 : ℝ) < c - R) (hM : 0 < M)
    (hv : ∀ x ∈ Icc (c - R) (c + R), verticalNorm g x R ≤ M) :
    ∀ z ∈ closedBall (c : ℂ) r, ‖g z‖ ≤
      2 * M * R / (((R - r) / 2)^2) := by
  have hR : 0 < R := hr.trans hrR
  let δ : ℝ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc' : (1/2 : ℝ) < c := by linarith
  have hcoords : ∀ w ∈ ball (c : ℂ) R,
      w.re ∈ Icc (c - R) (c + R) ∧ |w.im| ≤ R := by
    intro w hw
    have hw' : ‖w - (c : ℂ)‖ < R := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have hre := Complex.abs_re_le_norm (w - (c : ℂ))
    have him := Complex.abs_im_le_norm (w - (c : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
    obtain ⟨ha, hb⟩ := abs_le.mp hre
    exact ⟨⟨by linarith, by linarith⟩, him.trans hw'.le⟩
  have hball : ball (c : ℂ) R ⊆ halfPlane := by
    intro w hw
    exact hc.trans_le (hcoords w hw).1.1
  let W : ℂ → ℂ := fun w => Complex.wedgeIntegral (c : ℂ) w g
  have hgB : DifferentiableOn ℂ g (ball (c : ℂ) R) := hg.mono hball
  have hW : ∀ w ∈ ball (c : ℂ) R, HasDerivAt W (g w) w := by
    intro w hw
    exact hgB.isConservativeOn.hasDerivAt_wedgeIntegral hgB.continuousOn hw
  have hWd : DifferentiableOn ℂ W (ball (c : ℂ) R) :=
    fun w hw => (hW w hw).differentiableAt.differentiableWithinAt
  have hWim : ∀ w ∈ ball (c : ℂ) R, |(W w).im| ≤ M := by
    intro w hw
    exact (wedge_im_abs_le_verticalNorm g hg hreal c hc' w (hball hw)
      R hR.le (hcoords w hw).2).trans (hv w.re (hcoords w hw).1)
  let f : ℂ → ℂ := fun v => -Complex.I * W ((c : ℂ) + v)
  have hmaps : MapsTo (fun v : ℂ => (c : ℂ) + v) (ball 0 R) (ball (c : ℂ) R) := by
    intro v hv'
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hv'
  have hfd : DifferentiableOn ℂ f (ball 0 R) := by
    dsimp [f]
    exact (differentiableOn_const (-Complex.I)).mul
      (hWd.comp (by fun_prop) hmaps)
  have hf0 : f 0 = 0 := by simp [f, W, Complex.wedgeIntegral]
  have hfre : MapsTo f (ball 0 R) {v | v.re ≤ M} := by
    intro v hv'
    change (-Complex.I * W ((c : ℂ) + v)).re ≤ M
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]
    exact (le_abs_self _).trans (hWim _ (hmaps hv'))
  have hWnorm : ∀ w ∈ ball (c : ℂ) R, ‖W w‖ ≤
      2 * M * ‖w - (c : ℂ)‖ / (R - ‖w - (c : ℂ)‖) := by
    intro w hw
    have hv' : w - (c : ℂ) ∈ ball (0 : ℂ) R := by
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hw
    have hh := Complex.borelCaratheodory_zero hM hfd hfre hR hv' hf0
    simpa [f, norm_mul, show (c : ℂ) + (w - (c : ℂ)) = w by ring] using hh
  intro z hz
  have hclosed : closedBall z δ ⊆ ball (c : ℂ) R := by
    intro w hw
    have hwz : dist w z ≤ δ := mem_closedBall.mp hw
    have hzc : dist z (c : ℂ) ≤ r := mem_closedBall.mp hz
    have hd : dist w (c : ℂ) ≤ δ + r :=
      (dist_triangle w z (c : ℂ)).trans (add_le_add hwz hzc)
    exact hd.trans_lt (by dsimp [δ]; linarith)
  have hzs : z ∈ ball (c : ℂ) R := hclosed (mem_closedBall_self hδ.le)
  have hnorm : ∀ w ∈ sphere z δ, ‖W w‖ ≤ 2 * M * R / δ := by
    intro w hw
    have hwc : w ∈ closedBall z δ := sphere_subset_closedBall hw
    have hwR := hclosed hwc
    have hwz : dist w z ≤ δ := mem_closedBall.mp hwc
    have hzc : dist z (c : ℂ) ≤ r := mem_closedBall.mp hz
    have hdist : ‖w - (c : ℂ)‖ ≤ r + δ := by
      simpa only [dist_eq_norm, add_comm] using
        (dist_triangle w z (c : ℂ)).trans (add_le_add hwz hzc)
    have hden : δ ≤ R - ‖w - (c : ℂ)‖ := by dsimp [δ] at *; linarith
    have hnum : ‖w - (c : ℂ)‖ ≤ R := by linarith
    calc
      _ ≤ 2 * M * ‖w - (c : ℂ)‖ / (R - ‖w - (c : ℂ)‖) := hWnorm w hwR
      _ ≤ _ := by
        apply (div_le_div_iff₀ (lt_of_lt_of_le hδ hden) hδ).mpr
        have h1 := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 2 * M by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
        have h3 := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * M * R by positivity)
        linarith
  have hC := Complex.norm_cderiv_le hδ hnorm
  rw [Complex.cderiv_eq_deriv isOpen_ball hWd hδ hclosed, (hW z hzs).deriv] at hC
  change ‖g z‖ ≤ 2 * M * R / δ^2
  calc
    _ ≤ (2 * M * R / δ) / δ := hC
    _ = _ := by ring_nf

end MasterPackage.IndependentGeneralWedge
