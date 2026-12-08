import MasterPackage.IndependentGeneralWedge_uncompiled

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology Interval

namespace MasterPackage.IndependentAnchoredHolomorphicLimit

open IndependentGeneralWedge

/-! SOURCE PREPARED / UNCOMPILED. General holomorphic lift from vertical
real-part L1 Cauchy control, using complex Euler anchors. The disk geometry
and local-limit assembly adapt AttackOnCollatz/HolomorphicWedge.lean. -/

/-- Every point of the half-plane lies strictly inside a real-centered disk
which stays inside the half-plane. -/
theorem real_centered_disk (z : ℂ) (hz : z∈halfPlane) :
    ∃ c r R : ℝ, 1<c ∧ 0<r ∧ r<R ∧ (1/2 : ℝ)<c-R ∧ z∈ball (c : ℂ) r := by
  let a := z.re-1/2
  have ha : 0<a := by dsimp [a]; exact sub_pos.mpr hz
  let b := (z.im^2+1)/a + 2
  have hb : 0<b := by dsimp [b]; positivity
  let c := z.re+b
  have hc : 0<c-1/2 := by dsimp [c,a] at *; linarith
  have hab : a*b=z.im^2+1+2*a := by dsimp [b]; field_simp [ha.ne'] <;> ring
  have hb2 : 2≤b := by dsimp [b]; linarith [div_nonneg (by positivity : 0≤z.im^2+1) ha.le]
  have hc1 : 1<c := by dsimp [c]; dsimp [a] at ha; linarith
  have hsq : ‖z-(c : ℂ)‖^2=(z.re-c)^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
  have hsq' : ‖z-(c : ℂ)‖^2<(c-1/2)^2 := by
    rw [hsq]
    have he : c-1/2=a+b := by dsimp [c,a]; ring
    have he' : z.re-c= -b := by dsimp [c]; ring
    rw [he,he']
    nlinarith only [hab,sq_nonneg a,ha]
  have hd : dist z (c : ℂ)<c-1/2 := by
    rw [dist_eq_norm]
    by_contra h
    have hle : c-1/2≤‖z-(c : ℂ)‖ := le_of_not_gt h
    exact (not_le_of_gt hsq') (by gcongr)
  let r := (dist z (c : ℂ)+(c-1/2))/2
  let R := (r+(c-1/2))/2
  refine ⟨c,r,R,hc1,?_,?_,?_,?_⟩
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

/-- Quantitative Borel-Caratheodory at a real anchor, using the general
vertical L1 estimate on an enlarged rectangle to control the real part. -/
theorem anchored_disk_bound (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g halfPlane)
    (c R r M : ℝ) (hr : 0<r) (hrR : r<R)
    (hc : (1/2 : ℝ)<c-R) (hM : 0<M)
    (hanchor : ‖g (c : ℂ)‖≤M)
    (hv : ∀ x∈Icc (c-R-(c-R-1/2)/2) (c+R+(c-R-1/2)/2),
      verticalNorm g x (R+(c-R-1/2)/2)≤M*((c-R-1/2)/2)/32) :
    ∀ z∈closedBall (c : ℂ) r, ‖g z‖≤4*M*R/(R-r) := by
  let d : ℝ := (c-R-1/2)/2
  have hd : 0<d := by dsimp [d]; linarith
  have hR : 0<R := hr.trans hrR
  have hcoords : ∀ w∈ball (c : ℂ) R,
      c-R≤w.re ∧ w.re≤c+R ∧ |w.im|≤R := by
    intro w hw
    have hh : ‖w-(c : ℂ)‖<R := by simpa only [mem_ball,dist_eq_norm] using hw
    have hre := Complex.abs_re_le_norm (w-(c : ℂ))
    have him := Complex.abs_im_le_norm (w-(c : ℂ))
    simp only [Complex.sub_re,Complex.ofReal_re] at hre
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at him
    obtain ⟨hl,hu⟩ := abs_le.mp hre
    exact ⟨by linarith,by linarith,him.trans hh.le⟩
  have hball : ball (c : ℂ) R ⊆ halfPlane := by
    intro w hw
    exact hc.trans_le (hcoords w hw).1
  have hreal : ∀ w∈ball (c : ℂ) R, |(g w).re|≤M := by
    intro w hw
    obtain ⟨hl,hu,hi⟩ := hcoords w hw
    have hx : (1/2 : ℝ)<w.re-d := by dsimp [d]; linarith
    have hv' : ∀ a∈Icc (w.re-d) (w.re+d),
        verticalNorm g a (R+d)≤M*d/32 := by
      intro a ha
      apply hv a
      exact ⟨by dsimp [d] at *; linarith [ha.1],
        by dsimp [d] at *; linarith [ha.2]⟩
    have hh := REAL_PART_FROM_VERTICAL_L1 g hg w.re d (R+d) w.im (M*d/32)
      hd hx (by linarith) (by positivity) hv'
    have hmk : Complex.mk w.re w.im = w := by apply Complex.ext <;> rfl
    rw [hmk] at hh
    calc
      _≤_ := hh
      _=M := by field_simp [hd.ne'] <;> ring
  let f : ℂ → ℂ := fun v => g ((c : ℂ)+v)
  have hm : MapsTo (fun v : ℂ => (c : ℂ)+v) (ball 0 R) (ball (c : ℂ) R) := by
    intro v hv'
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hv'
  have hf : DifferentiableOn ℂ f (ball 0 R) :=
    (hg.mono hball).comp (by fun_prop) hm
  have hfre : MapsTo f (ball 0 R) {v | v.re≤M} := by
    intro v hv'
    exact (le_abs_self _).trans (hreal _ (hm hv'))
  intro z hz
  let v : ℂ := z-(c : ℂ)
  have hv : ‖v‖≤r := by simpa only [v,mem_closedBall,dist_eq_norm] using hz
  have hvR : v∈ball 0 R := by
    rw [mem_ball_zero_iff]
    exact hv.trans_lt hrR
  have hh := Complex.borelCaratheodory hM hf hfre hR hvR
  have hf0 : ‖f 0‖≤M := by simpa [f] using hanchor
  have he : f v=g z := by dsimp [f,v]; congr 1; ring
  have hden : 0<R-‖v‖ := by linarith
  have hden' : R-r≤R-‖v‖ := by linarith
  have hterm1 : 2*M*‖v‖/(R-‖v‖)≤2*M*R/(R-r) := by
    apply (div_le_div_of_nonneg_right _ hden.le).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hrR) hden')
    exact mul_le_mul_of_nonneg_left (hv.trans hrR.le) (by positivity)
  have hterm2 : ‖f 0‖*(R+‖v‖)/(R-‖v‖)≤2*M*R/(R-r) := by
    apply (div_le_div_of_nonneg_right _ hden.le).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hrR) hden')
    have h := mul_le_mul hf0 (show R+‖v‖≤2*R by linarith) (by positivity) hM.le
    nlinarith only [h]
  rw [he] at hh
  linarith only [hh,hterm1,hterm2]

theorem uniformCauchy_on_disk (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) halfPlane)
    (hAnchor : ∀ c : ℝ, 1<c → CauchySeq (fun n => F n (c : ℂ)))
    (hC : VerticalCauchy F) (c R r : ℝ) (hc1 : 1<c)
    (hr : 0<r) (hrR : r<R) (hc : (1/2 : ℝ)<c-R) :
    ∀ ε>0, ∃ N : ℕ, ∀ m≥N, ∀ n≥N,
      ∀ z∈closedBall (c : ℂ) r, ‖F m z-F n z‖≤ε := by
  intro ε hε
  let d : ℝ := (c-R-1/2)/2
  let M : ℝ := ε*(R-r)/(4*R)
  have hd : 0<d := by dsimp [d]; linarith
  have hR : 0<R := hr.trans hrR
  have hM : 0<M := by dsimp [M]; positivity
  have hleft : (1/2 : ℝ)<c-R-d := by dsimp [d]; linarith
  obtain ⟨N,hN⟩ := hC (c-R-d) (c+R+d) (R+d)
    hleft (by linarith) (by positivity) (M*d/32) (by positivity)
  obtain ⟨J,hJ⟩ := Metric.cauchySeq_iff.mp (hAnchor c hc1) M hM
  refine ⟨max N J, ?_⟩
  intro m hm n hn z hz
  have hA := (hJ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)).le
  rw [dist_eq_norm] at hA
  have h := anchored_disk_bound (F m-F n) ((hF m).sub (hF n)) c R r M
    hr hrR hc hM hA (hN m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)) z hz
  change ‖F m z-F n z‖≤4*M*R/(R-r) at h
  calc
    _≤_ := h
    _=ε := by dsimp [M]; field_simp [hR.ne',ne_of_gt (sub_pos.mpr hrR)] <;> ring

/-- Locally uniform complex convergence, with real-part vertical Cauchy
control and Cauchy values at the real Euler anchors c>1. -/
theorem exists_holomorphic_limit_of_anchored_verticalCauchy (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) halfPlane)
    (hAnchor : ∀ c : ℝ, 1<c → CauchySeq (fun n => F n (c : ℂ)))
    (hC : VerticalCauchy F) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G halfPlane ∧
      TendstoLocallyUniformlyOn F G atTop halfPlane := by
  classical
  have hpoint : ∀ z∈halfPlane, CauchySeq (fun n => F n z) := by
    intro z hz
    obtain ⟨c,r,R,hc1,hr,hrR,hc,hz'⟩ := real_centered_disk z hz
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := uniformCauchy_on_disk F hF hAnchor hC c R r hc1 hr hrR hc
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
    obtain ⟨c,r,R,hc1,hr,hrR,hc,hz'⟩ := real_centered_disk z hz
    refine ⟨ball (c : ℂ) r,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz'),?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := uniformCauchy_on_disk F hF hAnchor hC c R r hc1 hr hrR hc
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


end MasterPackage.IndependentAnchoredHolomorphicLimit
