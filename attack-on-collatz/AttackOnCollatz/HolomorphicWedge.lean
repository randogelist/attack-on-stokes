import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology Interval

namespace AttackOnCollatz.SharpAnalysis

def halfPlane : Set ℂ := {z | (1/2 : ℝ)<z.re}

theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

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
    apply hg.continuousOn.comp (by fun_prop)
    intro y hy
    exact hz'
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
  unfold Complex.wedgeIntegral
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
    zero_mul, add_zero, smul_eq_mul, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  simp only [← Complex.mk_eq_add_mul_I,hi,zero_add]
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
      exact hg.continuousOn.comp_continuous (by fun_prop) (fun _ => hz)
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
    exact differentiableOn_const.mul (hWd.comp (by fun_prop) hmaps)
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
    _=_ := by ring

/-- Every point of the half-plane lies strictly inside a real-centered disk
which stays inside the half-plane. -/
theorem real_centered_disk (z : ℂ) (hz : z∈halfPlane) :
    ∃ c r R : ℝ, 0<r ∧ r<R ∧ (1/2 : ℝ)<c-R ∧ z∈ball (c : ℂ) r := by
  let a := z.re-1/2
  have ha : 0<a := by dsimp [a]; exact sub_pos.mpr hz
  let b := (z.im^2+1)/a
  have hb : 0<b := by dsimp [b]; positivity
  let c := z.re+b
  have hc : 0<c-1/2 := by dsimp [c,a] at *; linarith
  have hab : a*b=z.im^2+1 := by dsimp [b]; field_simp [ha.ne']
  have hsq : ‖z-(c : ℂ)‖^2=(z.re-c)^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
  have hsq' : ‖z-(c : ℂ)‖^2<(c-1/2)^2 := by
    rw [hsq]
    have he : c-1/2=a+b := by dsimp [c,a]; ring
    have he' : z.re-c= -b := by dsimp [c]; ring
    rw [he,he']
    nlinarith only [hab,sq_nonneg a]
  have hd : dist z (c : ℂ)<c-1/2 := by
    rw [dist_eq_norm]
    by_contra h
    have hle : c-1/2≤‖z-(c : ℂ)‖ := le_of_not_gt h
    exact (not_le_of_gt hsq') (by gcongr)
  let r := (dist z (c : ℂ)+(c-1/2))/2
  let R := (r+(c-1/2))/2
  refine ⟨c,r,R,?_,?_,?_,?_⟩
  · dsimp [r]; linarith [dist_nonneg (x := z) (y := (c : ℂ))]
  · dsimp [R,r]; linarith
  · dsimp [R,r]; linarith
  · change dist z (c : ℂ)<r
    dsimp [r]; linarith

/-- Symmetric Cauchy condition on all compact vertical strips. -/
def VerticalCauchy (F : ℕ → ℂ → ℂ) : Prop :=
  ∀ a b T : ℝ, (1/2 : ℝ)<a → a≤b → 0<T →
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ m≥N, ∀ n≥N,
      ∀ x∈Icc a b, verticalNorm (F m-F n) x T≤ε

theorem uniformCauchy_on_disk (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) halfPlane)
    (hreal : ∀ n (x : ℝ), (1/2 : ℝ)<x → (F n (x : ℂ)).im=0)
    (hC : VerticalCauchy F) (c R r : ℝ) (hr : 0<r) (hrR : r<R)
    (hc : (1/2 : ℝ)<c-R) :
    ∀ ε>0, ∃ N : ℕ, ∀ m≥N, ∀ n≥N,
      ∀ z∈closedBall (c : ℂ) r, ‖F m z-F n z‖≤ε := by
  intro ε hε
  have hR : 0<R := hr.trans hrR
  let δ : ℝ := (R-r)/2
  let M : ℝ := ε*δ^2/(2*R)
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨N,hN⟩ := hC (c-R) (c+R) R hc (by linarith) hR M hM
  refine ⟨N,?_⟩
  intro m hm n hn z hz
  have h := disk_bound_of_verticalNorm (F m-F n)
    ((hF m).sub (hF n)) (fun x hx => by
      simp only [Pi.sub_apply,Complex.sub_im,hreal m x hx,hreal n x hx,sub_self])
    c R r M hr hrR hc hM (hN m hm n hn) z hz
  change ‖F m z-F n z‖≤2*M*R/δ^2 at h
  calc
    _≤_ := h
    _=ε := by dsimp [M]; field_simp [hR.ne',hδ.ne'] <;> ring

/-- Complete local-uniform receiving lemma for principal (real-axis-real)
holomorphic approximants. No imaginary normalization or RH premise. -/
theorem exists_holomorphic_limit_of_verticalCauchy (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) halfPlane)
    (hreal : ∀ n (x : ℝ), (1/2 : ℝ)<x → (F n (x : ℂ)).im=0)
    (hC : VerticalCauchy F) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G halfPlane ∧
      TendstoLocallyUniformlyOn F G atTop halfPlane := by
  classical
  have hpoint : ∀ z∈halfPlane, CauchySeq (fun n => F n z) := by
    intro z hz
    obtain ⟨c,r,R,hr,hrR,hc,hz'⟩ := real_centered_disk z hz
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := uniformCauchy_on_disk F hF hreal hC c R r hr hrR hc
      (ε/2) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hN m hm n hn z (ball_subset_closedBall hz')).trans_lt (by linarith)
  let G : ℂ → ℂ := fun z => if h : z∈halfPlane then
    Classical.choose (cauchySeq_tendsto_of_complete (hpoint z h)) else 0
  have hlim : ∀ z∈halfPlane, Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
    intro z hz
    simp only [G,dif_pos hz]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hpoint z hz))
  have hLU : TendstoLocallyUniformlyOn F G atTop halfPlane := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z hz
    obtain ⟨c,r,R,hr,hrR,hc,hz'⟩ := real_centered_disk z hz
    refine ⟨ball (c : ℂ) r,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz'),?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := uniformCauchy_on_disk F hF hreal hC c R r hr hrR hc
      (ε/2) (by positivity)
    refine eventually_atTop.2 ⟨N,fun n hn w hw => ?_⟩
    have hwD : w∈halfPlane := by
      have h := Complex.abs_re_le_norm (w-(c : ℂ))
      have hd : ‖w-(c : ℂ)‖<r := by simpa only [mem_ball,dist_eq_norm] using hw
      have hl := (abs_le.mp h).1
      simp only [Complex.sub_re,Complex.ofReal_re] at hl
      change (1/2 : ℝ)<w.re
      linarith
    have ht : Tendsto (fun m => dist (F m w) (F n w)) atTop
        (𝓝 (dist (G w) (F n w))) :=
      (hlim w hwD).dist tendsto_const_nhds
    have he : dist (G w) (F n w)≤ε/2 :=
      le_of_tendsto ht (eventually_atTop.2 ⟨N,fun m hm => by
        rw [dist_eq_norm]
        exact hN m hm n hn w (ball_subset_closedBall hw)⟩)
    exact he.trans_lt (by linarith)
  exact ⟨G,(hLU.differentiableOn (Eventually.of_forall hF) halfPlane_open).analyticOnNhd
    halfPlane_open,hLU⟩

end AttackOnCollatz.SharpAnalysis
