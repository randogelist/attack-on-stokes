import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology Interval ComplexConjugate

namespace MasterPackage.IndependentGeneralWedge

def halfPlane : Set ℂ := {z | (1/2 : ℝ)<z.re}

theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The vertical affine line with fixed real part is continuous. -/
theorem continuous_mk_const_re (x : ℝ) :
    Continuous (fun t : ℝ => Complex.mk x t) := by
  have h : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  simpa only [Complex.mk_eq_add_mul_I] using h

def verticalNorm (g : ℂ → ℂ) (x T : ℝ) : ℝ :=
  ∫ t in Icc (-T) T, |(g (Complex.mk x t)).re|

/-- Principal-character shortcut: an anchored wedge primitive has imaginary
part equal to the vertical integral of the real part. The horizontal
segment contributes no imaginary part. -/
theorem wedge_im (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g halfPlane)
    (hreal : ∀ x : ℝ, (1/2 : ℝ)<x → (g (x : ℂ)).im=0)
    (c : ℝ) (hc : (1/2 : ℝ)<c) (z : ℂ) (hz : z∈halfPlane) :
    (Complex.wedgeIntegral (c : ℂ) z g).im =
      ∫ t in (0 : ℝ)..z.im, (g (Complex.mk z.re t)).re := by
  have hz' : (1/2 : ℝ)<z.re := hz
  have hh : ContinuousOn (fun x : ℝ => g (x : ℂ)) (uIcc c z.re) := by
    apply hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
    intro x hx
    change (1/2 : ℝ)<x
    exact (lt_min hc hz').trans_le hx.1
  have hv : ContinuousOn (fun y : ℝ => g (Complex.mk z.re y))
      (uIcc 0 z.im) := by
    have hcomp := hg.continuousOn.comp
      (continuous_mk_const_re z.re).continuousOn
      (fun _ _ => hz')
    simpa only [Function.comp_apply] using hcomp
  have hi : (∫ x in c..z.re, g (x : ℂ)).im=0 := by
    have he := Complex.imCLM.intervalIntegral_comp_comm hh.intervalIntegrable
    change (∫ x in c..z.re, (g (x : ℂ)).im) =
      (∫ x in c..z.re, g (x : ℂ)).im at he
    rw [← he]
    calc
      _=∫ _x in c..z.re, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hreal x ((lt_min hc hz').trans_le hx.1)
      _=0 := by simp
  have hr := Complex.reCLM.intervalIntegral_comp_comm hv.intervalIntegrable
  change (∫ y in (0 : ℝ)..z.im, (g (Complex.mk z.re y)).re) =
    (∫ y in (0 : ℝ)..z.im, g (Complex.mk z.re y)).re at hr
  have hvint :
      (∫ y in (0 : ℝ)..z.im,
        g ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y in (0 : ℝ)..z.im, g (Complex.mk z.re y) := by
    apply intervalIntegral.integral_congr
    intro y _hy
    simp only [Complex.mk_eq_add_mul_I]
  unfold Complex.wedgeIntegral
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    smul_eq_mul]
  rw [hvint, Complex.add_im, hi, zero_add, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  exact hr.symm

theorem wedge_im_abs_le_verticalNorm (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g halfPlane)
    (hreal : ∀ x : ℝ, (1/2 : ℝ)<x → (g (x : ℂ)).im=0)
    (c : ℝ) (hc : (1/2 : ℝ)<c) (z : ℂ) (hz : z∈halfPlane)
    (T : ℝ) (hT : 0≤T) (ht : |z.im|≤T) :
    |(Complex.wedgeIntegral (c : ℂ) z g).im|≤verticalNorm g z.re T := by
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
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    rcases Set.mem_uIoc.mp h with h | h <;> constructor <;> linarith [h.1,h.2]
  change |∫ t in (0 : ℝ)..z.im,f t|≤∫ t in Icc (-T) T,|f t|
  calc
    _≤∫ t in uIoc (0 : ℝ) z.im, |f t| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc
          (f := f) (a := (0 : ℝ)) (b := z.im) (μ := volume))
    _≤_ := setIntegral_mono_set hint
      (Filter.Eventually.of_forall (fun t => abs_nonneg (f t))) hsub.eventuallyLE

/-- Borel--Carathéodory applied to the primitive, followed by Cauchy's
derivative estimate. This is a quantitative local replacement for the
area-L1 derivative identity in the B-tier record. -/
theorem disk_bound_of_verticalNorm (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g halfPlane)
    (hreal : ∀ x : ℝ, (1/2 : ℝ)<x → (g (x : ℂ)).im=0)
    (c R r M : ℝ) (hr : 0<r) (hrR : r<R)
    (hc : (1/2 : ℝ)<c-R) (hM : 0<M)
    (hv : ∀ x∈Icc (c-R) (c+R), verticalNorm g x R≤M) :
    ∀ z∈closedBall (c : ℂ) r, ‖g z‖≤
      2*M*R/(((R-r)/2)^2) := by
  have hR : 0<R := hr.trans hrR
  let δ : ℝ := (R-r)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hc' : (1/2 : ℝ)<c := by linarith
  have hcoords : ∀ w∈ball (c : ℂ) R,
      w.re∈Icc (c-R) (c+R) ∧ |w.im|≤R := by
    intro w hw
    have hw' : ‖w-(c : ℂ)‖<R := by simpa only [mem_ball,dist_eq_norm] using hw
    have hre := Complex.abs_re_le_norm (w-(c : ℂ))
    have him := Complex.abs_im_le_norm (w-(c : ℂ))
    simp only [Complex.sub_re,Complex.ofReal_re] at hre
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at him
    obtain ⟨ha,hb⟩ := abs_le.mp hre
    exact ⟨⟨by linarith,by linarith⟩,him.trans hw'.le⟩
  have hball : ball (c : ℂ) R ⊆ halfPlane := by
    intro w hw
    exact hc.trans_le (hcoords w hw).1.1
  let W : ℂ → ℂ := fun w => Complex.wedgeIntegral (c : ℂ) w g
  have hgB : DifferentiableOn ℂ g (ball (c : ℂ) R) := hg.mono hball
  have hW : ∀ w∈ball (c : ℂ) R, HasDerivAt W (g w) w := by
    intro w hw
    exact hgB.isConservativeOn.hasDerivAt_wedgeIntegral hgB.continuousOn hw
  have hWd : DifferentiableOn ℂ W (ball (c : ℂ) R) :=
    fun w hw => (hW w hw).differentiableAt.differentiableWithinAt
  have hWim : ∀ w∈ball (c : ℂ) R, |(W w).im|≤M := by
    intro w hw
    exact (wedge_im_abs_le_verticalNorm g hg hreal c hc' w (hball hw)
      R hR.le (hcoords w hw).2).trans (hv w.re (hcoords w hw).1)
  let f : ℂ → ℂ := fun v => -Complex.I*W ((c : ℂ)+v)
  have hmaps : MapsTo (fun v : ℂ => (c : ℂ)+v) (ball 0 R) (ball (c : ℂ) R) := by
    intro v hv'
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hv'
  have hfd : DifferentiableOn ℂ f (ball 0 R) := by
    dsimp [f]
    exact (differentiableOn_const (-Complex.I)).mul
      (hWd.comp (by fun_prop) hmaps)
  have hf0 : f 0=0 := by simp [f,W,Complex.wedgeIntegral]
  have hfre : MapsTo f (ball 0 R) {v | v.re≤M} := by
    intro v hv'
    change (-Complex.I*W ((c : ℂ)+v)).re≤M
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,
      Complex.I_im,neg_zero,zero_mul,neg_one_mul,zero_sub,neg_neg]
    exact (le_abs_self _).trans (hWim _ (hmaps hv'))
  have hWnorm : ∀ w∈ball (c : ℂ) R, ‖W w‖≤
      2*M*‖w-(c : ℂ)‖/(R-‖w-(c : ℂ)‖) := by
    intro w hw
    have hv' : w-(c : ℂ)∈ball (0 : ℂ) R := by
      simpa only [mem_ball,dist_eq_norm,sub_zero] using hw
    have hh := Complex.borelCaratheodory_zero hM hfd hfre hR hv' hf0
    simpa [f,norm_mul,show (c : ℂ)+(w-(c : ℂ))=w by ring] using hh
  intro z hz
  have hz' : dist z (c : ℂ)≤r := hz
  have hclosed : closedBall z δ ⊆ ball (c : ℂ) R := by
    intro w hw
    have hd : dist w (c : ℂ)≤δ+r :=
      (dist_triangle w z (c : ℂ)).trans (add_le_add hw hz')
    exact hd.trans_lt (by dsimp [δ]; linarith)
  have hzs : z∈ball (c : ℂ) R := hclosed (mem_closedBall_self hδ.le)
  have hnorm : ∀ w∈sphere z δ, ‖W w‖≤2*M*R/δ := by
    intro w hw
    have hwc : w∈closedBall z δ := sphere_subset_closedBall hw
    have hwR := hclosed hwc
    have hdist : ‖w-(c : ℂ)‖≤r+δ := by
      rw [← dist_eq_norm]
      exact (dist_triangle w z (c : ℂ)).trans (by linarith [show dist w z≤δ from hwc])
    have hden : δ≤R-‖w-(c : ℂ)‖ := by dsimp [δ] at *; linarith
    have hnum : ‖w-(c : ℂ)‖≤R := by linarith
    calc
      _≤2*M*‖w-(c : ℂ)‖/(R-‖w-(c : ℂ)‖) := hWnorm w hwR
      _≤_ := by
        apply (div_le_div_iff₀ (lt_of_lt_of_le hδ hden) hδ).mpr
        have h1 := mul_le_mul_of_nonneg_left hnum (show 0≤2*M by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
        have h3 := mul_le_mul_of_nonneg_left hden (show 0≤2*M*R by positivity)
        linarith
  have hC := Complex.norm_cderiv_le hδ hnorm
  rw [Complex.cderiv_eq_deriv isOpen_ball hWd hδ hclosed,(hW z hzs).deriv] at hC
  change ‖g z‖≤2*M*R/δ^2
  calc
    _≤(2*M*R/δ)/δ := hC
    _=_ := by ring_nf

/-!
SOURCE PREPARED / UNCOMPILED. The real-axis-real wedge estimate above is
ported from AttackOnCollatz/HolomorphicWedge.lean at d277179fe9a64a006b7a4042b9c2013f6ef0c703.
The new reflection step below removes its principal-character restriction:
symmetrizing a shifted holomorphic function gives the real part at any
height, with a vertical L1 estimate on the original, wider strip.
-/

def horizontalSym (g : ℂ → ℂ) (h : ℝ) (z : ℂ) : ℂ :=
  (g (z + (h : ℂ)*Complex.I) + conj (g (conj z + (h : ℂ)*Complex.I))) / 2

theorem horizontalSym_differentiableOn (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g halfPlane) (h : ℝ) :
    DifferentiableOn ℂ (horizontalSym g h) halfPlane := by
  let f : ℂ → ℂ := fun z => g (z+(h : ℂ)*Complex.I)
  have hf : DifferentiableOn ℂ f halfPlane := by
    exact hg.comp (by fun_prop) (fun z hz => by
      change (1/2 : ℝ)<z.re at hz
      change (1/2 : ℝ) < (z+(h : ℂ)*Complex.I).re
      simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub,neg_zero,
        add_zero] using hz)
  have hfc : DifferentiableOn ℂ (conj ∘ f ∘ conj) halfPlane := by
    intro z hz
    have hz' : conj z ∈ halfPlane := by simpa [halfPlane] using hz
    have hd := (hf (conj z) hz').differentiableAt (halfPlane_open.mem_nhds hz')
    exact (differentiableAt_conj_conj_iff.mpr hd).differentiableWithinAt
  change DifferentiableOn ℂ (fun z => (f z+(conj ∘ f ∘ conj) z)/2) halfPlane
  exact (hf.add hfc).div_const 2

theorem horizontalSym_real (g : ℂ → ℂ) (h x : ℝ) :
    (horizontalSym g h (x : ℂ)).im = 0 := by
  unfold horizontalSym
  rw [Complex.div_im]
  simp [Complex.normSq_apply]

theorem horizontalSym_re (g : ℂ → ℂ) (h x t : ℝ) :
    (horizontalSym g h (Complex.mk x t)).re =
      ((g (Complex.mk x (t+h))).re+(g (Complex.mk x (-t+h))).re)/2 := by
  have he : Complex.mk x t+(h : ℂ)*Complex.I = Complex.mk x (t+h) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hc : conj (Complex.mk x t)+(h : ℂ)*Complex.I = Complex.mk x (-t+h) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  unfold horizontalSym
  rw [he,hc,Complex.div_re]
  simp [Complex.normSq_apply]
  <;> ring

/-- Shifted symmetric integration costs no increase in the L1 bound
except the enlargement of the height window. -/
theorem shifted_abs_integral_le (u : ℝ → ℝ) (hu : Continuous u)
    (R T h : ℝ) (hR : 0 ≤ R) (hT : R+|h| ≤ T) :
    (∫ t in Icc (-R) R, |u (t+h)|) ≤ ∫ t in Icc (-T) T, |u t| := by
  have hRR : -R ≤ R := by linarith
  have hshift : -R+h ≤ R+h := by linarith
  have he : (∫ t in Icc (-R) R, |u (t+h)|) =
      ∫ t in Icc (-R+h) (R+h), |u t| := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hRR,← intervalIntegral.integral_of_le hshift,
      intervalIntegral.integral_comp_add_right (fun t => |u t|) h]
  rw [he]
  apply setIntegral_mono_set (hu.abs.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall (fun t => abs_nonneg (u t)))
  have hsub : Icc (-R+h) (R+h) ⊆ Icc (-T) T := by
    intro t ht
    exact ⟨by linarith [ht.1,neg_le_abs h],by linarith [ht.2,le_abs_self h]⟩
  exact hsub.eventuallyLE

theorem reflected_abs_integral_eq (u : ℝ → ℝ) (R h : ℝ) (hR : 0 ≤ R) :
    (∫ t in Icc (-R) R, |u (-t+h)|) = ∫ t in Icc (-R) R, |u (t+h)| := by
  have hRR : -R ≤ R := by linarith
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hRR,← intervalIntegral.integral_of_le hRR]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg (f := fun t => |u (t+h)|)
      (a := -R) (b := R))

theorem HORIZONTAL_SYM_VERTICAL_NORM_LE
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g halfPlane)
    (x R T h : ℝ) (hx : (1/2 : ℝ)<x) (hR : 0 ≤ R)
    (hT : R+|h| ≤ T) :
    verticalNorm (horizontalSym g h) x R ≤ verticalNorm g x T := by
  let u : ℝ → ℝ := fun t => (g (Complex.mk x t)).re
  have hu0 : Continuous (fun t : ℝ => g (Complex.mk x t)) :=
    hg.continuousOn.comp_continuous (continuous_mk_const_re x) (fun _ => hx)
  have hu : Continuous u := by
    dsimp [u]
    exact Complex.continuous_re.comp hu0
  have hi : IntegrableOn (fun t => |u (t+h)|) (Icc (-R) R) :=
    (hu.comp (by fun_prop : Continuous (fun t : ℝ => t+h))).abs.continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun t => |u (-t+h)|) (Icc (-R) R) :=
    (hu.comp (by fun_prop : Continuous (fun t : ℝ => -t+h))).abs.continuousOn.integrableOn_Icc
  have hs : IntegrableOn (fun t => |(horizontalSym g h (Complex.mk x t)).re|)
      (Icc (-R) R) := by
    have hc : Continuous (fun t : ℝ => horizontalSym g h (Complex.mk x t)) :=
      (horizontalSym_differentiableOn g hg h).continuousOn.comp_continuous
        (continuous_mk_const_re x) (fun _ => hx)
    exact (Complex.continuous_re.comp hc).abs.continuousOn.integrableOn_Icc
  unfold verticalNorm
  calc
    _ ≤ ∫ t in Icc (-R) R, (|u (t+h)|+|u (-t+h)|)/2 := by
      apply integral_mono hs ((hi.add hj).div_const 2)
      intro t
      change |(horizontalSym g h (Complex.mk x t)).re| ≤
        (|(g (Complex.mk x (t+h))).re|+
          |(g (Complex.mk x (-t+h))).re|)/2
      rw [horizontalSym_re,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ = ∫ t in Icc (-R) R, |u (t+h)| := by
      rw [integral_div,integral_add hi hj,reflected_abs_integral_eq u R h hR]
      ring
    _ ≤ _ := shifted_abs_integral_le u hu R T h hR hT

/-- The real-part value at an arbitrary height is recovered from the
real-axis-real wedge estimate applied to the symmetrized translate. -/
theorem REAL_PART_FROM_VERTICAL_L1
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g halfPlane)
    (x R T h M : ℝ) (hR : 0<R) (hx : (1/2 : ℝ)<x-R)
    (hT : R+|h| ≤ T) (hM : 0<M)
    (hv : ∀ a ∈ Icc (x-R) (x+R), verticalNorm g a T ≤ M) :
    |(g (Complex.mk x h)).re| ≤ 32*M/R := by
  have hr : 0<R/2 := by positivity
  have hrR : R/2<R := by linarith
  have hs := disk_bound_of_verticalNorm (horizontalSym g h)
    (horizontalSym_differentiableOn g hg h) (fun a _ => horizontalSym_real g h a)
    x R (R/2) M hr hrR hx hM
    (fun a ha => (HORIZONTAL_SYM_VERTICAL_NORM_LE g hg a R T h
      (hx.trans_le ha.1) hR.le hT).trans (hv a ha))
    (x : ℂ) (mem_closedBall_self hr.le)
  have hre : (horizontalSym g h (x : ℂ)).re = (g (Complex.mk x h)).re := by
    have hh := horizontalSym_re g h x 0
    simpa [Complex.mk_eq_add_mul_I] using hh
  rw [← hre]
  calc
    _ ≤ ‖horizontalSym g h (x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hs
    _ = _ := by field_simp [hR.ne'] <;> ring

end MasterPackage.IndependentGeneralWedge