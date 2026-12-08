import MasterPackage.IndependentMovingWidthArithmetic_uncompiled
import MasterPackage.IndependentSubsqrtSharpFrontdoor_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators Interval

namespace MasterPackage.IndependentMovingSharpShortGap

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentMovingWidthScalars IndependentMovingWidthArithmetic
open AHVRPNTMovingAbelUniformBase AHVRPNTMovingAbelNumerics
open IndependentGoodCutoffAbel IndependentDensityOneSharpL1

/-! SOURCE PREPARED / UNCOMPILED. No new axiom.
This is the moving-width, not fixed-abscissa, short-gap estimate.
The cutoff tail costs at most 648 K/sqrt(log A); the horizontal
prime-and-pole drift costs at most 18 K/sqrt(log A).
The smooth completion correction is uniformly continuous on every
fixed compact height strip. Thus the literal moving response has
vanishing variation over all sufficiently late O(sqrt(A)) gaps. -/

theorem MOVING_CORRECTED_SUM_SHORT_GAP
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A X : ℕ) (K t : ℝ)
    (hA : 1≤A) (hLog : 1≤Real.log (A:ℝ))
    (hAX : A≤X) (hXA : X≤2*A)
    (hK : 0≤K) (hgap : (X:ℝ)-(A:ℝ)≤K*Real.sqrt (A:ℝ)) :
    ‖correctedPrimeSum χ X (responsePoint X t)-
      correctedPrimeSum χ A (responsePoint A t)‖ ≤ 666*K/logRoot A := by
  let u := logRoot A
  let b := width X
  let c := width A
  let s := Real.sqrt (A:ℝ)
  have hu1 : 1≤u := logRoot_ge_one hLog
  have hu : 0<u := by linarith
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hx : 0<(X:ℝ) := ha.trans_le (by exact_mod_cast hAX)
  have hs : 0<s := Real.sqrt_pos.2 ha
  have hu2 : u^2=Real.log (A:ℝ) := logRoot_sq hLog
  obtain ⟨hb,hbc,hblo,hdrift⟩ := MOVING_WIDTH_FRAME A X K hA hLog hAX hXA hK hgap
  change 0<b at hb
  change b≤c at hbc
  change 1/(2*u)≤b at hblo
  change c-b≤K/(2*s*u^3) at hdrift
  have hlog2 : Real.log (X:ℝ)≤2*u^2 := by
    rw [hu2]
    calc
      _≤Real.log (2*(A:ℝ)) := Real.log_le_log hx (by exact_mod_cast hXA)
      _=Real.log 2+Real.log (A:ℝ) := Real.log_mul (by norm_num) ha.ne'
      _≤_ := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hbu : 1≤b*(2*u) := (div_le_iff₀ (by positivity : 0<2*u)).mp hblo
  have hbu' : u/2≤b*Real.log (A:ℝ) := by
    rw [←hu2]
    have h := mul_le_mul_of_nonneg_right hbu hu.le
    nlinarith only [h]
  have hExp : Real.exp (-b*Real.log (A:ℝ))≤Real.exp (-u/2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hprod :
      (Real.log (X:ℝ)+1)*Real.exp (-b*Real.log (A:ℝ))≤648/u := by
    have hl : 0≤Real.log (X:ℝ)+1 := by
      have hh := Real.log_nonneg (show (1:ℝ)≤X by
        exact_mod_cast (hA.trans hAX))
      linarith
    calc
      _≤(2*u^2+1)*Real.exp (-u/2) :=
        mul_le_mul (by linarith) hExp (Real.exp_pos _).le (by positivity)
      _≤_ := LOG_FACTOR_EXP_HALF_LE u hu1
  have hCut := CORRECTED_SUM_CUTOFF_DRIFT χ A X hA hAX b t hb.le
  have hCut' :
      ‖correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point b t)‖≤648*K/u := by
    have hnon : 0≤(Real.log (X:ℝ)+1)*Real.exp (-b*Real.log (A:ℝ))/s := by
      have hl := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast (hA.trans hAX))
      positivity
    change ‖correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point b t)‖≤
      ((X:ℝ)-(A:ℝ))*((Real.log (X:ℝ)+1)*Real.exp (-b*Real.log (A:ℝ))/s) at hCut
    calc
      _≤_ := hCut
      _≤(K*s)*((Real.log (X:ℝ)+1)*Real.exp (-b*Real.log (A:ℝ))/s) :=
        mul_le_mul_of_nonneg_right hgap hnon
      _=K*((Real.log (X:ℝ)+1)*Real.exp (-b*Real.log (A:ℝ))) := by
        field_simp [hs.ne'] <;> ring
      _≤K*(648/u) := mul_le_mul_of_nonneg_left hprod hK
      _=_ := by ring
  have hInv : 1/b≤2*u := by
    apply (div_le_iff₀ hb).mpr
    simpa only [mul_comm] using hbu
  have hInv2 := mul_le_mul hInv hInv (by positivity : 0≤1/b) (by positivity : 0≤2*u)
  have hu_le_sq : u≤u^2 := by
    have hh := mul_le_mul_of_nonneg_right hu1 hu.le
    nlinarith only [hh]
  have hcoef : 4/b^2+1/b≤18*u^2 := by
    rw [show 4/b^2=4*(1/b)^2 by ring]
    nlinarith only [hInv,hInv2,hu_le_sq]
  have hHor := CORRECTED_SUM_HORIZONTAL_DRIFT χ A hA b c t hb hbc
  have hHor' : ‖correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)‖≤18*K/u := by
    change ‖correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)‖≤
      2*s*((c-b)*(4/b^2+1/b)) at hHor
    calc
      _≤_ := hHor
      _≤2*s*((K/(2*s*u^3))*(18*u^2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hdrift hcoef (by positivity) (by positivity)) (by positivity)
      _=_ := by field_simp [hs.ne',hu.ne'] <;> ring
  change ‖correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point c t)‖≤666*K/u
  rw [show correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point c t)=
    (correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point b t))+
    (correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)) by ring]
  exact (norm_add_le _ _).trans (by linarith only [hCut',hHor'])

/-- Uniform compact-height correction continuity, including the boundary
b=0. No estimates of the digamma derivative are required. -/
theorem CORRECTION_WIDTH_UNIFORM_SMALL
    {q : ℕ} (χ : DirichletCharacter ℂ q) (T ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ A X : ℕ, R≤A → A≤X →
      ∀ t∈Icc (-T) T,
        ‖completionCorrection χ (responsePoint X t)-
          completionCorrection χ (responsePoint A t)‖<ε := by
  have hcompact : IsCompact (correctionStrip T) := isCompact_Icc.prod isCompact_Icc
  have hsub : correctionStrip T⊆correctionDomain := by
    intro p hp
    exact ⟨hp.1.1,Set.mem_univ _⟩
  have huc := hcompact.uniformContinuousOn_of_continuous
    ((CORRECTION_PAIR_CONTINUOUS_ON χ).mono hsub)
  obtain ⟨δ,hδ,hnear⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨J,hJ⟩ := (Metric.tendsto_atTop.mp width_tendsto_zero) (δ/2) (by linarith)
  refine ⟨max J 2,?_⟩
  intro A X hA hAX t ht
  have hJA : J≤A := (le_max_left _ _).trans hA
  have hJX : J≤X := hJA.trans hAX
  have hA2 : 2≤A := (le_max_right _ _).trans hA
  have hX2 : 2≤X := hA2.trans hAX
  have hpa : (width A,t)∈correctionStrip T :=
    ⟨⟨WIDTH_NONNEG A,WIDTH_LE_WIDTH_TWO A hA2⟩,ht⟩
  have hpx : (width X,t)∈correctionStrip T :=
    ⟨⟨WIDTH_NONNEG X,WIDTH_LE_WIDTH_TWO X hX2⟩,ht⟩
  have hd : dist (width X,t) (width A,t)<δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨(dist_triangle (width X) 0 (width A)).trans_lt (by
      rw [dist_comm (0:ℝ) (width A)]
      linarith only [hJ X hJX,hJ A hJA]),hδ⟩
  have hc := hnear (width X,t) hpx (width A,t) hpa hd
  simpa only [correctionPair,responsePoint,dist_eq_norm] using hc

/-- Uniform response oscillation over a square-root predecessor gap,
proved from the literal finite arithmetic response. -/
theorem MOVING_RESPONSE_SQRT_GAP_SMALL
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K T ε : ℝ) (hK : 0≤K) (hε : 0<ε) :
    ∃ R : ℕ, ∀ A X : ℕ, R≤A → A≤X →
      (X:ℝ)-(A:ℝ)≤K*Real.sqrt (A:ℝ) →
      ∀ t∈Icc (-T) T, |approxResponse χ X t-approxResponse χ A t|<ε := by
  obtain ⟨R1,hR1⟩ := CORRECTION_WIDTH_UNIFORM_SMALL χ T (ε/2) (by linarith)
  have hlog : Tendsto (fun A : ℕ => Real.log (A:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨R2,hR2⟩ := eventually_atTop.1 ((tendsto_atTop.1 hlog) 1)
  have hsqrt : Tendsto (fun A : ℕ => Real.sqrt (A:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨R3,hR3⟩ := eventually_atTop.1 ((tendsto_atTop.1 hsqrt) K)
  have hvan : Tendsto (fun A : ℕ => 666*K/logRoot A) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using logRoot_inv_tendsto_zero.const_mul (666*K)
  obtain ⟨R4,hR4⟩ := (Metric.tendsto_atTop.mp hvan) (ε/2) (by linarith)
  refine ⟨max 2 (max R1 (max R2 (max R3 R4))),?_⟩
  intro A X hA hAX hgap t ht
  have hA2 : 2≤A := (le_max_left _ _).trans hA
  have hrest := (le_max_right 2 _).trans hA
  have h1 := (le_max_left R1 _).trans hrest
  have hrest' := (le_max_right R1 _).trans hrest
  have h2 := (le_max_left R2 _).trans hrest'
  have hrest'' := (le_max_right R2 _).trans hrest'
  have h3 := (le_max_left R3 R4).trans hrest''
  have h4 := (le_max_right R3 R4).trans hrest''
  have hXA : X≤2*A := by
    have hs := mul_le_mul_of_nonneg_right (hR3 A h3) (Real.sqrt_nonneg (A:ℝ))
    have hsq := Real.sq_sqrt (show 0≤(A:ℝ) by positivity)
    have hh : (X:ℝ)≤2*(A:ℝ) := by nlinarith only [hgap,hs,hsq]
    exact_mod_cast hh
  have hc := hR1 A X h1 hAX t ht
  have hp := MOVING_CORRECTED_SUM_SHORT_GAP χ A X K t (by omega)
    (hR2 A h2) hAX hXA hK hgap
  have hsmall := hR4 A h4
  rw [Real.dist_eq,sub_zero] at hsmall
  have hp' : ‖correctedPrimeSum χ X (responsePoint X t)-
      correctedPrimeSum χ A (responsePoint A t)‖<ε/2 :=
    hp.trans_lt ((le_abs_self _).trans_lt hsmall)
  unfold approxResponse
  rw [←Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans_lt
  rw [show (completionCorrection χ (responsePoint X t)-
      correctedPrimeSum χ X (responsePoint X t))-
      (completionCorrection χ (responsePoint A t)-
      correctedPrimeSum χ A (responsePoint A t)) =
      (completionCorrection χ (responsePoint X t)-
        completionCorrection χ (responsePoint A t))-
      (correctedPrimeSum χ X (responsePoint X t)-
        correctedPrimeSum χ A (responsePoint A t)) by ring]
  exact (norm_sub_le _ _).trans_lt (by linarith only [hc,hp'])

#print axioms MOVING_CORRECTED_SUM_SHORT_GAP
#print axioms CORRECTION_WIDTH_UNIFORM_SMALL
#print axioms MOVING_RESPONSE_SQRT_GAP_SMALL

end MasterPackage.IndependentMovingSharpShortGap
