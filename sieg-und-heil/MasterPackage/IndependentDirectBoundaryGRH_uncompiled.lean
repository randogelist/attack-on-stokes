import MasterPackage.IndependentLiteralHolomorphicPrimeLimit_uncompiled
import MasterPackage.IndependentSubsqrtSharpFrontdoor_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace MasterPackage.IndependentDirectBoundaryGRH

open LanglandsAssembly AHVRPNTSharpCutoff
open GrandRHPrincipalZeta
open IndependentGeneralWedge IndependentAnchoredHolomorphicLimit
open IndependentLiteralHolomorphicPrimeLimit
open IndependentSubsqrtSharpFrontdoor
open SectorIdentityMinimal
open IndependentDenseOnePointEdges IndependentGlobalZeroDefectEdges
open NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Direct route from fixed-abscissa Cauchy control to right-zero exclusion.
The analytic limit is the corrected prime sum, not a supplied holomorphic
completed-response object. For nonprincipal characters its negative is
the logarithmic derivative on the Euler region. At conductor one the
same limit is the negative logarithmic derivative of pole-cleared zeta.
The standard completion and reflection identities then give literal GRH.
No use of the standing sharp AHVRPNT axiom is intended.
The principal ODE argument adapts AttackOnCollatz/SharpPrincipalBridge.lean.
-/

abbrev principal : DirichletCharacter ℂ 1 := 1

/-- The limit supplies the genuine ODE for the pole-cleared zeta on
the Euler half-plane. This avoids any extra Gamma logarithmic derivative. -/
theorem principal_euler_ode (G : ℂ → ℂ)
    (hG : TendstoLocallyUniformlyOn (approximant principal) G atTop halfPlane)
    (s : ℂ) (hs : 1<s.re) :
    (-G s)*zetaPoleCleared s=deriv zetaPoleCleared s := by
  have hsD : s∈halfPlane := by change (1/2 : ℝ)<s.re; linarith
  have hvalue := HOLOMORPHIC_PRIME_LIMIT_EULER_VALUE principal G hG s hs
  have he : G s = -deriv riemannZeta s/riemannZeta s-1/(s-1) := by
    simpa only [eulerTarget,DirichletCharacter.LFunction_modOne_eq,if_pos rfl] using hvalue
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
  rw [he,zetaPoleCleared_eq s hs0 hs1,hd']
  field_simp [hzeta,sub_ne_zero.mpr hs1] <;> ring

/-- A holomorphic multiplier of the derivative of an analytic nonzero
function rules out zeros, by strict decrease of vanishing order. -/
theorem poleCleared_noRightZero (G : ℂ → ℂ)
    (hGa : AnalyticOnNhd ℂ G halfPlane)
    (hG : TendstoLocallyUniformlyOn (approximant principal) G atTop halfPlane) :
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

theorem principal_fixedCauchy_to_xi_right_zero_exclusion
    (h : FixedAbscissaCauchy principal) :
    ∀ s : ℂ, (1/2 : ℝ)<s.re → entireRiemannXi s≠0 := by
  obtain ⟨G,hGa,hG⟩ := FIXED_CAUCHY_TO_LITERAL_HOLOMORPHIC_PRIME_LIMIT principal h
  have hR := poleCleared_noRightZero G hGa hG
  intro s hs
  have hspos : 0<s.re := by linarith
  have hs0 : s≠0 := by intro he; rw [he] at hs; norm_num at hs
  have hγ : Complex.Gammaℝ s≠0 := Complex.Gammaℝ_ne_zero_of_re_pos hspos
  have hfactor : entireRiemannXi s =
      (s/2)*Complex.Gammaℝ s*zetaPoleCleared s := by
    unfold entireRiemannXi zetaPoleCleared
    field_simp [hs0,hγ] <;> ring
  rw [hfactor]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hs0 (by norm_num)) hγ) (hR s hs)

theorem primitive_one_has_modulus_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (he : χ=1) :
    q=1 := by
  subst χ
  have hc := (DirichletCharacter.isPrimitive_def _).mp hp
  rw [DirichletCharacter.conductor_one] at hc
  exact hc.symm

theorem modulus_one_character_eq_one (χ : DirichletCharacter ℂ 1) :
    χ=1 := by
  ext x
  rw [Subsingleton.elim x (1 : ZMod 1)]
  simp

/-- The nonprincipal Euler identity needs no Gamma-factor logarithmic
derivative and no normalization of an abstract harmonic conjugate. -/
theorem NONPRINCIPAL_FIXED_CAUCHY_TO_LFUNCTION_RIGHT_ZERO_EXCLUSION
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ≠1)
    (h : FixedAbscissaCauchy χ) :
    ∀ s : ℂ, (1/2 : ℝ)<s.re → DirichletCharacter.LFunction χ s≠0 := by
  have hq : q≠1 := by
    intro he
    subst q
    exact hne (modulus_one_character_eq_one χ)
  obtain ⟨G,hGa,hG⟩ := FIXED_CAUCHY_TO_LITERAL_HOLOMORPHIC_PRIME_LIMIT χ h
  have hF : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hne
  have hAnchor : DirichletCharacter.LFunction χ (2 : ℂ)≠0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hne) (by norm_num)
  have hEuler (s : ℂ) (hs : 1<s.re) :
      (-G) s * DirichletCharacter.LFunction χ s =
        deriv (DirichletCharacter.LFunction χ) s := by
    have hg := HOLOMORPHIC_PRIME_LIMIT_EULER_VALUE χ G hG s hs
    have hn : DirichletCharacter.LFunction χ s≠0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hne) hs.le
    change -G s * DirichletCharacter.LFunction χ s = _
    rw [hg,eulerTarget,if_neg hq,sub_zero]
    field_simp [hn] <;> ring
  exact HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
    (DirichletCharacter.LFunction χ) (-G) hF hAnchor hGa.neg hEuler

theorem NONPRINCIPAL_FIXED_CAUCHY_TO_COMPLETION_RIGHT_ZERO_EXCLUSION
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ≠1)
    (h : FixedAbscissaCauchy χ) :
    ∀ s : ℂ, (1/2 : ℝ)<s.re → completion χ s≠0 := by
  intro s hs hz
  have hs0 : s≠0 := by intro he; rw [he] at hs; norm_num at hs
  have hc : DirichletCharacter.completedLFunction χ s=0 := by
    unfold completion at hz
    rw [if_neg hne] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (q : ℂ))))
  apply NONPRINCIPAL_FIXED_CAUCHY_TO_LFUNCTION_RIGHT_ZERO_EXCLUSION χ hne h s hs
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0),
    hc,zero_div]

/-- General primitive completion exclusion without a HarmonicAnalyticLift
argument. The conductor-one branch removes the pole before taking a
logarithmic derivative; all other primitive characters are nonprincipal. -/
theorem FIXED_CAUCHY_TO_PRIMITIVE_COMPLETION_RIGHT_ZERO_EXCLUSION
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (h : FixedAbscissaCauchy χ) :
    ∀ s : ℂ, (1/2 : ℝ)<s.re → completion χ s≠0 := by
  by_cases he : χ=1
  · have hq := primitive_one_has_modulus_one hp he
    subst q
    subst χ
    intro s hs
    simpa only [completion,if_pos rfl] using
      principal_fixedCauchy_to_xi_right_zero_exclusion h s hs
  · exact NONPRINCIPAL_FIXED_CAUCHY_TO_COMPLETION_RIGHT_ZERO_EXCLUSION χ he h

theorem FAMILY_FIXED_CAUCHY_TO_LITERAL_PRIMITIVE_GRH
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → FixedAbscissaCauchy χ) :
    PoissonLelong.PrimitiveDirichletGRH := by
  apply AHVRPNTOnlyGRHCore.RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH
    AHVRPNTStandardCompletionBridge.standardPrimitiveCompletionBridge
  intro q _ χ hp
  exact FIXED_CAUCHY_TO_PRIMITIVE_COMPLETION_RIGHT_ZERO_EXCLUSION χ hp (h q χ hp)

/-- Conditional direct frontdoor. No separate harmonic-lift provider
occurs in this signature; all new analytic edges remain uncompiled. -/
theorem SUBSQRT_GRAM_TO_LITERAL_PRIMITIVE_GRH_DIRECT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U AX P) cut) :
    PoissonLelong.PrimitiveDirichletGRH :=
  FAMILY_FIXED_CAUCHY_TO_LITERAL_PRIMITIVE_GRH
    (SUBSQRT_GRAM_TO_FIXED_ABSCISSA_CAUCHY U AX P cut hc h)

#print axioms principal_fixedCauchy_to_xi_right_zero_exclusion
#print axioms NONPRINCIPAL_FIXED_CAUCHY_TO_LFUNCTION_RIGHT_ZERO_EXCLUSION
#print axioms FIXED_CAUCHY_TO_PRIMITIVE_COMPLETION_RIGHT_ZERO_EXCLUSION
#print axioms FAMILY_FIXED_CAUCHY_TO_LITERAL_PRIMITIVE_GRH
#print axioms SUBSQRT_GRAM_TO_LITERAL_PRIMITIVE_GRH_DIRECT

end MasterPackage.IndependentDirectBoundaryGRH
