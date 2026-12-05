import AttackOnCollatz.HolomorphicWedge
import LanglandsAssembly.AHVRPNTHarmonicOnlyGRHTarget
import LanglandsAssembly.GrandRHPrincipalZeta

set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace AttackOnCollatz.SharpPrincipal

open LanglandsAssembly
open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelDiscreteReadoutClosure
open AHVRPNTFixedTailEventualClosure
open AHVRPNTOnlyCompletionBridgeClosure
open GrandRHPrincipalZeta
open SharpAnalysis

abbrev principal : DirichletCharacter ℂ 1 := 1

/-- The literal principal AHVRPNT hypothesis, not a global axiom. -/
abbrev PrincipalSharp : Prop := SharpReconstruction principal

theorem principal_fixedCauchy (h : PrincipalSharp) :
    FixedAbscissaCauchy principal :=
  SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE principal
    (MOVING_ABSCISSA_CANCELLATION_TRANSFER principal
      (MOVING_ABEL_CONTROL_NATIVE principal)
      (AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY principal h))

/-- The actual corrected prime sum is an entire function at every
positive cutoff, including the removable point s=1. -/
theorem finiteIntegral_eq_neg_dslope (X : ℕ) (hX : 0<X) (s : ℂ) :
    (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ)^(-s)) =
      -dslope (fun z : ℂ => (X : ℂ)^(1-z)) 1 s := by
  have hx : 0<(X : ℝ) := by exact_mod_cast hX
  have hx0 : (X : ℂ)≠0 := by exact_mod_cast hX.ne'
  by_cases hs : s=1
  · subst s
    rw [dslope_same]
    have hd := (((hasDerivAt_id' (1 : ℂ)).const_sub (1 : ℂ)).const_cpow
      (Or.inl hx0)).deriv
    have he : deriv (fun z : ℂ => (X : ℂ)^(1-z)) 1 =
        -Complex.log (X : ℂ) := by simpa using hd
    rw [he,neg_neg]
    simp only [Complex.cpow_neg_one,← Complex.ofReal_inv,
      intervalIntegral.integral_ofReal,integral_inv_of_pos zero_lt_one hx,
      div_one,Complex.ofReal_log hx.le,Complex.ofReal_natCast]
  · have hnot : (0 : ℝ)∉uIcc 1 (X : ℝ) := by
      intro h
      rw [uIcc_of_le (by exact_mod_cast hX : (1:ℝ)≤X)] at h
      linarith [h.1]
    rw [integral_cpow (Or.inr ⟨by simpa using neg_ne_neg.mpr hs,hnot⟩),
      dslope_of_ne _ hs,slope_def_field]
    rw [show -s+1=1-s by ring,sub_self,Complex.cpow_zero,Complex.one_cpow]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr hs.symm] <;> ring

theorem finiteIntegral_differentiable (X : ℕ) (hX : 0<X) :
    Differentiable ℂ (fun s : ℂ => ∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ)^(-s)) := by
  have hx : (X : ℂ)≠0 := by exact_mod_cast hX.ne'
  have hpow : Differentiable ℂ (fun z : ℂ => (X : ℂ)^(1-z)) :=
    (differentiable_const.sub differentiable_id).const_cpow (Or.inl hx)
  have hd : DifferentiableOn ℂ (dslope (fun z : ℂ => (X : ℂ)^(1-z)) 1) univ :=
    (Complex.differentiableOn_dslope (by simp : (univ : Set ℂ)∈𝓝 (1 : ℂ))).mpr
      hpow.differentiableOn
  have he : (fun s : ℂ => ∫ u in (1 : ℝ)..(X : ℝ),(u : ℂ)^(-s)) =
      fun s => -dslope (fun z : ℂ => (X : ℂ)^(1-z)) 1 s := by
    funext s
    exact finiteIntegral_eq_neg_dslope X hX s
  rw [he,← differentiableOn_univ]
  exact hd.neg

theorem primeSum_differentiable (X : ℕ) :
    Differentiable ℂ (primeSum principal X) := by
  classical
  unfold primeSum
  apply Differentiable.fun_sum
  intro n hn
  by_cases h : n=0
  · subst n
    simpa only [LSeries.term_zero] using
      (differentiable_const : Differentiable ℂ (fun _ : ℂ => (0 : ℂ)))
  · have hn0 : (n : ℂ)≠0 := by exact_mod_cast h
    simp only [LSeries.term_of_ne_zero h]
    exact differentiable_const.div
      (differentiable_id.const_cpow (Or.inl hn0))
      (fun z => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))

theorem principal_twist (n : ℕ) :
    twistCoeff principal n=(ArithmeticFunction.vonMangoldt n : ℂ) := by
  unfold twistCoeff
  rw [Subsingleton.elim (n : ZMod 1) 1,map_one,one_mul]

theorem principal_primeSum_real (X : ℕ) (x : ℝ) :
    (primeSum principal X (x : ℂ)).im=0 := by
  unfold primeSum
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro n hn
  by_cases h : n=0
  · simp [h]
  · rw [LSeries.term_of_ne_zero h,principal_twist,
      ← Complex.ofReal_natCast,← Complex.ofReal_cpow (Nat.cast_nonneg n) x,
      ← Complex.ofReal_div,Complex.ofReal_im]

theorem finiteIntegral_real (X : ℕ) (hX : 0<X) (x : ℝ) :
    (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ)^(-(x : ℂ))).im=0 := by
  have he : (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ)^(-(x : ℂ))) =
      ((∫ u in (1 : ℝ)..(X : ℝ), u^(-x)) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro u hu
    have hXu : (1 : ℝ)≤X := by exact_mod_cast hX
    rw [uIcc_of_le hXu] at hu
    rw [Complex.ofReal_cpow (zero_le_one.trans hu.1),Complex.ofReal_neg]
  rw [he,Complex.ofReal_im]

/-- Successor indexing removes the irrelevant zero cutoff. -/
def approximant (n : ℕ) (z : ℂ) : ℂ :=
  correctedPrimeSum principal (n+1) z

theorem approximant_differentiable (n : ℕ) :
    Differentiable ℂ (approximant n) := by
  unfold approximant correctedPrimeSum
  simp only [if_pos rfl]
  exact (primeSum_differentiable (n+1)).sub
    (finiteIntegral_differentiable (n+1) (by omega))

theorem approximant_real (n : ℕ) (x : ℝ) :
    (approximant n (x : ℂ)).im=0 := by
  unfold approximant correctedPrimeSum
  simp only [if_pos rfl,Complex.sub_im,principal_primeSum_real,
    finiteIntegral_real (n+1) (by omega),sub_self]

theorem approximant_verticalCauchy (h : PrincipalSharp) :
    VerticalCauchy approximant := by
  intro a b T ha hab hT ε hε
  have h0 : 0<a-1/2 := by linarith
  have h01 : a-1/2≤b-1/2 := by linarith
  obtain ⟨N,hN⟩ := principal_fixedCauchy h T (a-1/2) (b-1/2) hT h0 h01 ε hε
  refine ⟨N,?_⟩
  intro m hm n hn x hx
  have hxl : a-1/2≤x-1/2 := by linarith [hx.1]
  have hxr : x-1/2≤b-1/2 := by linarith [hx.2]
  have he : ∀ t : ℝ, point (x-1/2) t=Complex.mk x t := by
    intro t
    apply Complex.ext <;> simp [point] <;> ring
  have hdiff : ∀ m n : ℕ, verticalNorm (approximant m-approximant n) x T =
      localL1 (fun t => fixedResponse principal (n+1) (x-1/2) t -
        fixedResponse principal (m+1) (x-1/2) t) T := by
    intro i j
    unfold verticalNorm localL1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [Pi.sub_apply,approximant,fixedResponse,he,Complex.sub_re]
    congr 1 <;> ring
  rw [hdiff]
  rcases le_total m n with hmn | hnm
  · exact hN (m+1) (n+1) (by omega) (by omega) (x-1/2) hxl hxr
  · have hh := hN (n+1) (m+1) (by omega) (by omega) (x-1/2) hxl hxr
    have hswap : localL1 (fun t => fixedResponse principal (n+1) (x-1/2) t -
          fixedResponse principal (m+1) (x-1/2) t) T =
        localL1 (fun t => fixedResponse principal (m+1) (x-1/2) t -
          fixedResponse principal (n+1) (x-1/2) t) T := by
      unfold localL1
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact abs_sub_comm _ _
    exact hswap.le.trans hh

/-- Principal holomorphic arithmetic limit. The gamma correction cancels
from every Cauchy difference, so no digamma limit is required. -/
theorem principal_correctedPrimeLimit (h : PrincipalSharp) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G halfPlane ∧
      TendstoLocallyUniformlyOn approximant G atTop halfPlane :=
  exists_holomorphic_limit_of_verticalCauchy approximant
    (fun n => (approximant_differentiable n).differentiableOn)
    (fun n x _ => approximant_real n x) (approximant_verticalCauchy h)

/-- The Euler identification is the ordinary absolutely convergent
von-Mangoldt Dirichlet series, with the exact continuous pole term. -/
theorem approximant_tendsto_euler (s : ℂ) (hs : 1<s.re) :
    Tendsto (fun n => approximant n s) atTop
      (𝓝 (-deriv riemannZeta s/riemannZeta s-1/(s-1))) := by
  have hsum : HasSum (LSeries.term (twistCoeff principal) s)
      (-deriv riemannZeta s/riemannZeta s) := by
    have he : twistCoeff principal =
        fun n => (ArithmeticFunction.vonMangoldt n : ℂ) := funext principal_twist
    rw [he]
    exact zeta_logDerivative_hasSum s hs
  have hp := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hp' : Tendsto (fun n : ℕ => primeSum principal (n+1) s) atTop
      (𝓝 (-deriv riemannZeta s/riemannZeta s)) := by
    exact hp.comp (tendsto_add_atTop_nat 1)
  have hneg : (-s).re < -1 := by simpa only [Complex.neg_re] using neg_lt_neg hs
  have heval : (∫ u in Ioi (1 : ℝ), (u : ℂ)^(-s))=1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt hneg zero_lt_one]
    simp only [Complex.ofReal_one,Complex.one_cpow,show -s+1=-(s-1) by ring,
      neg_div_neg_eq]
  have hi : Tendsto (fun n : ℕ => ∫ u in (1 : ℝ)..(n : ℝ),(u : ℂ)^(-s))
      atTop (𝓝 (1/(s-1))) := by
    rw [← heval]
    exact intervalIntegral_tendsto_integral_Ioi _
      (integrableOn_Ioi_cpow_of_lt hneg zero_lt_one) tendsto_natCast_atTop_atTop
  have hi' := hi.comp (tendsto_add_atTop_nat 1)
  simpa only [approximant,correctedPrimeSum,if_pos rfl,Nat.cast_add,Nat.cast_one]
    using hp'.sub hi'

/-- The limit supplies the genuine ODE for the pole-cleared zeta on
the Euler half-plane. This avoids any extra Gamma logarithmic derivative. -/
theorem principal_euler_ode (G : ℂ → ℂ)
    (hG : TendstoLocallyUniformlyOn approximant G atTop halfPlane)
    (s : ℂ) (hs : 1<s.re) :
    (-G s)*zetaPoleCleared s=deriv zetaPoleCleared s := by
  have hsD : s∈halfPlane := by change (1/2 : ℝ)<s.re; linarith
  have hvalue := tendsto_nhds_unique (hG.tendsto_at hsD) (approximant_tendsto_euler s hs)
  have hs0 : s≠0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s≠1 := by intro h; rw [h] at hs; norm_num at hs
  have hzeta := riemannZeta_ne_zero_of_one_le_re hs.le
  have hlocal : zetaPoleCleared =ᶠ[𝓝 s] (fun z => (z-1)*riemannZeta z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
      with z hz
    exact zetaPoleCleared_eq z (by intro h; rw [h] at hz; norm_num at hz)
      (by intro h; rw [h] at hz; norm_num at hz)
  have hd : HasDerivAt (fun z => (z-1)*riemannZeta z)
      (riemannZeta s+(s-1)*deriv riemannZeta s) s := by
    have hdz : DifferentiableAt ℂ riemannZeta s :=
      differentiableAt_riemannZeta hs1
    simpa only [one_mul,add_comm] using ((hasDerivAt_id' s).sub_const 1).mul hdz.hasDerivAt
  have hd' := (hd.congr_of_eventuallyEq hlocal).deriv
  rw [hvalue,zetaPoleCleared_eq s hs0 hs1,hd']
  field_simp [hzeta,sub_ne_zero.mpr hs1] <;> ring

/-- A holomorphic multiplier of the derivative of an analytic nonzero
function rules out zeros, by strict decrease of vanishing order. -/
theorem poleCleared_noRightZero (G : ℂ → ℂ)
    (hGa : AnalyticOnNhd ℂ G halfPlane)
    (hG : TendstoLocallyUniformlyOn approximant G atTop halfPlane) :
    ∀ s∈halfPlane, zetaPoleCleared s≠0 := by
  have hZ : AnalyticOnNhd ℂ zetaPoleCleared halfPlane := by
    intro z hz
    exact zetaPoleCleared_analyticAt z (lt_trans (by norm_num) hz)
  have hP : IsPreconnected halfPlane :=
    (Complex.convex_halfSpace_re_gt (1/2 : ℝ)).isPreconnected
  have hH : AnalyticOnNhd ℂ (-G) halfPlane := hGa.neg
  have hDZ : AnalyticOnNhd ℂ (deriv zetaPoleCleared) halfPlane :=
    fun z hz => (hZ z hz).deriv
  have h2 : (2 : ℂ)∈halfPlane := by norm_num [halfPlane]
  have hanchor : zetaPoleCleared 2≠0 :=
    zetaPoleCleared_ne_zero_of_one_le_re 2 (by norm_num)
  have hev : (-G)*zetaPoleCleared =ᶠ[𝓝 (2 : ℂ)] deriv zetaPoleCleared := by
    apply Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ)<(2 : ℂ).re))
    intro z hz
    exact principal_euler_ode G hG z hz
  have heq := (hH.mul hZ).eqOn_of_preconnected_of_eventuallyEq hDZ hP h2 hev
  intro z hz hzero
  have hlocal : (-G)*zetaPoleCleared =ᶠ[𝓝 z] deriv zetaPoleCleared :=
    Filter.eventually_of_mem (halfPlane_open.mem_nhds hz) (fun w hw => heq hw)
  have hOrd := analyticOrderAt_congr hlocal
  have hdrop := (hZ z hz).analyticOrderAt_deriv_add_one
  have hdrop' : analyticOrderAt (deriv zetaPoleCleared) z+1 =
      analyticOrderAt zetaPoleCleared z := by simpa only [hzero,sub_zero] using hdrop
  rw [← hOrd,analyticOrderAt_mul (hH z hz) (hZ z hz)] at hdrop'
  have hf : analyticOrderAt zetaPoleCleared z≠⊤ := by
    intro htop
    have he := hZ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hP hz
      (analyticOrderAt_eq_top.mp htop)
    exact hanchor (he h2)
  have hh : analyticOrderAt (-G) z≠⊤ := by
    intro ht
    exact hf (by simpa [ht] using hdrop'.symm)
  have hsum : analyticOrderAt (-G) z+analyticOrderAt zetaPoleCleared z≠⊤ :=
    fun h => (ENat.add_eq_top.mp h).elim hh hf
  have hn := congrArg ENat.toNat hdrop'
  rw [ENat.toNat_add hsum (by simp : (1 : ℕ∞)≠⊤),ENat.toNat_add hh hf] at hn
  change (analyticOrderAt (-G) z).toNat+(analyticOrderAt zetaPoleCleared z).toNat+1 =
    (analyticOrderAt zetaPoleCleared z).toNat at hn
  omega

/-- The exact conditional RH bridge, not an inhabitant of the sharp
reconstruction hypothesis. -/
theorem principal_sharp_implies_RH (h : PrincipalSharp) : RiemannHypothesis := by
  obtain ⟨G,hGa,hG⟩ := principal_correctedPrimeLimit h
  have hR := poleCleared_noRightZero G hGa hG
  intro s hz htriv hs1
  have hs0 : s≠0 := by
    intro he
    rw [he,riemannZeta_zero] at hz
    norm_num at hz
  have hGamma : Complex.Gammaℝ s≠0 := by
    intro he
    obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ k =>
      apply htriv
      refine ⟨k,?_⟩
      rw [hn]
      push_cast
      ring
  have hZ : completedRiemannZeta s=0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hGamma
  have hXi : entireRiemannXi s=0 := by
    rw [entireRiemannXi_eq_completedRiemannZeta hs0 hs1,hZ,mul_zero]
  have hright : ¬ (1/2 : ℝ)<s.re := by
    intro hs
    apply hR s hs
    rw [zetaPoleCleared_eq s hs0 hs1,hz,mul_zero]
  have hleft : ¬ s.re<(1/2 : ℝ) := by
    intro hs
    have href : (1-s)∈halfPlane := by
      change (1/2 : ℝ)<(1-s : ℂ).re
      simp only [Complex.sub_re,Complex.one_re]
      linarith
    have hr0 : (1-s : ℂ)≠0 := sub_ne_zero.mpr hs1.symm
    have hr1 : (1-s : ℂ)≠1 := by intro he; exact hs0 (by linear_combination -he)
    have hXr : entireRiemannXi (1-s)=0 := by rw [entireRiemannXi_one_sub,hXi]
    rw [entireRiemannXi_eq_completedRiemannZeta hr0 hr1] at hXr
    have hCr : completedRiemannZeta (1-s)=0 :=
      (mul_eq_zero.mp hXr).resolve_left (mul_ne_zero
        (mul_ne_zero (by norm_num) hr0) (sub_ne_zero.mpr hr1))
    have hzr : riemannZeta (1-s)=0 := by
      rw [riemannZeta_def_of_ne_zero hr0,hCr,zero_div]
    exact hR (1-s) href (by rw [zetaPoleCleared_eq _ hr0 hr1,hzr,mul_zero])
  exact le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)

end AttackOnCollatz.SharpPrincipal
