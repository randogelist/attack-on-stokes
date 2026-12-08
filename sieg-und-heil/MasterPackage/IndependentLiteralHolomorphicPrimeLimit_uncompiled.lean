import MasterPackage.IndependentAnchoredHolomorphicLimit_uncompiled
import LanglandsAssembly.AHVRPNTStandardCompletionBridge
import LanglandsAssembly.GrandRHPrincipalZeta

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace MasterPackage.IndependentLiteralHolomorphicPrimeLimit

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentGeneralWedge IndependentAnchoredHolomorphicLimit

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
General complex-character corrected prime sums are entire at positive
finite cutoffs. Their real-part vertical Cauchy estimates follow from
FixedAbscissaCauchy because the completion correction cancels identically.
The complex Euler-series anchors are obtained by absolute convergence.
The finite-integral removable-point and Cauchy bookkeeping adapt the
principal-character source AttackOnCollatz/SharpPrincipalBridge.lean.
-/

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

theorem primeSum_differentiable {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Differentiable ℂ (primeSum χ X) := by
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

def approximant {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (z : ℂ) : ℂ :=
  correctedPrimeSum χ (n+1) z

theorem approximant_differentiable {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    Differentiable ℂ (approximant χ n) := by
  classical
  unfold approximant correctedPrimeSum
  by_cases hq : q=1
  · simp only [if_pos hq]
    exact (primeSum_differentiable χ (n+1)).sub
      (finiteIntegral_differentiable (n+1) (by omega))
  · simp only [if_neg hq,sub_zero]
    exact primeSum_differentiable χ (n+1)

theorem approximant_verticalCauchy {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : FixedAbscissaCauchy χ) : VerticalCauchy (approximant χ) := by
  intro a b T ha hab hT ε hε
  have h0 : 0<a-1/2 := by linarith
  have h01 : a-1/2≤b-1/2 := by linarith
  obtain ⟨N,hN⟩ := h T (a-1/2) (b-1/2) hT h0 h01 ε hε
  refine ⟨N,?_⟩
  intro m hm n hn x hx
  have hxl : a-1/2≤x-1/2 := by linarith [hx.1]
  have hxr : x-1/2≤b-1/2 := by linarith [hx.2]
  have he : ∀ t : ℝ, point (x-1/2) t=Complex.mk x t := by
    intro t
    apply Complex.ext <;> simp [point] <;> ring
  have hdiff : ∀ m n : ℕ, verticalNorm (approximant χ m-approximant χ n) x T =
      localL1 (fun t => fixedResponse χ (n+1) (x-1/2) t -
        fixedResponse χ (m+1) (x-1/2) t) T := by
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
    have hswap : localL1 (fun t => fixedResponse χ (n+1) (x-1/2) t -
          fixedResponse χ (m+1) (x-1/2) t) T =
        localL1 (fun t => fixedResponse χ (m+1) (x-1/2) t -
          fixedResponse χ (n+1) (x-1/2) t) T := by
      unfold localL1
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact abs_sub_comm _ _
    exact hswap.le.trans hh

theorem twist_hasSum_euler {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1<s.re) :
    HasSum (LSeries.term (twistCoeff χ) s)
      (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) := by
  have hsum : LSeriesSummable (twistCoeff χ) s := by
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hL : LSeries (twistCoeff χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [← hL]
  exact hsum.LSeriesHasSum

theorem principal_integral_tendsto_euler (s : ℂ) (hs : 1<s.re) :
    Tendsto (fun n : ℕ => ∫ u in (1 : ℝ)..((n+1 : ℕ) : ℝ),(u : ℂ)^(-s))
      atTop (𝓝 (1/(s-1))) := by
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
  exact hi.comp (tendsto_add_atTop_nat 1)

def eulerTarget {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
    (if q=1 then 1/(s-1) else 0)

theorem approximant_tendsto_euler {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1<s.re) :
    Tendsto (fun n => approximant χ n s) atTop (𝓝 (eulerTarget χ s)) := by
  have hp := (twist_hasSum_euler χ s hs).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hp' : Tendsto (fun n : ℕ => primeSum χ (n+1) s) atTop
      (𝓝 (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)) :=
    hp.comp (tendsto_add_atTop_nat 1)
  by_cases hq : q=1
  · simpa only [approximant,correctedPrimeSum,eulerTarget,if_pos hq] using
      hp'.sub (principal_integral_tendsto_euler s hs)
  · simpa only [approximant,correctedPrimeSum,eulerTarget,if_neg hq,sub_zero] using hp'

/-- The receiving harmonic limit, without any real-axis reality condition
on the primitive character and without an assumed harmonic lift. -/
theorem FIXED_CAUCHY_TO_LITERAL_HOLOMORPHIC_PRIME_LIMIT
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h : FixedAbscissaCauchy χ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G halfPlane ∧
      TendstoLocallyUniformlyOn (approximant χ) G atTop halfPlane :=
  exists_holomorphic_limit_of_anchored_verticalCauchy (approximant χ)
    (fun n => (approximant_differentiable χ n).differentiableOn)
    (fun c hc => (approximant_tendsto_euler χ (c : ℂ) (by simpa using hc)).cauchySeq)
    (approximant_verticalCauchy χ h)

theorem HOLOMORPHIC_PRIME_LIMIT_EULER_VALUE
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (G : ℂ → ℂ) (hG : TendstoLocallyUniformlyOn (approximant χ) G atTop halfPlane)
    (s : ℂ) (hs : 1<s.re) : G s=eulerTarget χ s := by
  have hsD : s∈halfPlane := by change (1/2 : ℝ)<s.re; linarith
  exact tendsto_nhds_unique (hG.tendsto_at hsD) (approximant_tendsto_euler χ s hs)

#print axioms approximant_differentiable
#print axioms approximant_verticalCauchy
#print axioms FIXED_CAUCHY_TO_LITERAL_HOLOMORPHIC_PRIME_LIMIT

end MasterPackage.IndependentLiteralHolomorphicPrimeLimit
