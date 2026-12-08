import MasterPackage.WeilXiThetaEnvelopeV50_uncompiled
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
noncomputable section

open Complex Real Set MeasureTheory
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilXiThetaPolynomialV50

open WeilContourCountV44
open WeilXiThetaSplitV50
open WeilXiThetaEnvelopeV50

/-! UNCOMPILED. A genuine finite entire polynomial approximant of
the principal Xi, with explicit infinite-tail, exponential Taylor
and finite coefficient error terms. The scalar theta-moment
enclosures remain numerical inputs; no zero-count premise is used. -/

def expTaylor (K : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, z^k/(k.factorial : ℂ)

def thetaTaylor (K : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  expTaylor K (s*((Real.log t/2 : ℝ) : ℂ))

def momentDensity (k : ℕ) (t : ℝ) : ℂ :=
  thetaPrefactor t*(((Real.log t/2 : ℝ) : ℂ)^k/(k.factorial : ℂ))

def thetaMoment (T : ℝ) (k : ℕ) : ℂ :=
  ∫ t in (1 : ℝ)..T, momentDensity k t

def thetaTaylorDensity (K : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  thetaPrefactor t*(thetaTaylor K s t+thetaTaylor K (1-s) t)

def momentPolynomial (K : ℕ) (c : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, c k*(s^k+(1-s)^k)

def xiPolynomial (K : ℕ) (c : ℕ → ℂ) (s : ℂ) : ℂ :=
  1/2+(s*(s-1)/2)*momentPolynomial K c s

theorem XI_POLYNOMIAL_ENTIRE (K : ℕ) (c : ℕ → ℂ) :
    Differentiable ℂ (xiPolynomial K c) := by
  unfold xiPolynomial momentPolynomial
  fun_prop

theorem thetaRemainder_continuousAt (t : ℝ) (ht : 0<t) :
    ContinuousAt thetaRemainder t := by
  have h := continuousAt_jacobiTheta
    (τ := Complex.I*(t : ℂ)) (by simpa using ht)
  have hc : ContinuousAt (fun x : ℝ => Complex.I*(x : ℂ)) t := by fun_prop
  exact (h.comp hc).sub continuousAt_const

theorem thetaPrefactor_continuousAt (t : ℝ) (ht : 0<t) :
    ContinuousAt thetaPrefactor t := by
  have h0 : (t : ℂ)≠0 := by exact_mod_cast ht.ne'
  unfold thetaPrefactor
  exact (thetaRemainder_continuousAt t ht).div (by fun_prop)
    (mul_ne_zero (by norm_num) h0)

theorem momentDensity_continuousAt (k : ℕ) (t : ℝ) (ht : 0<t) :
    ContinuousAt (momentDensity k) t := by
  have h := thetaPrefactor_continuousAt t ht
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht.ne'
  unfold momentDensity
  fun_prop

theorem thetaTaylorDensity_eq_sum (K : ℕ) (s : ℂ) (t : ℝ) :
    thetaTaylorDensity K s t =
      ∑ k ∈ Finset.range K, momentDensity k t*(s^k+(1-s)^k) := by
  unfold thetaTaylorDensity thetaTaylor expTaylor momentDensity
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_pow,mul_pow]
  ring

theorem THETA_TAYLOR_INTEGRAL_EQ_MOMENT_POLYNOMIAL
    (T : ℝ) (hT : 1≤T) (K : ℕ) (s : ℂ) :
    (∫ t in (1 : ℝ)..T, thetaTaylorDensity K s t) =
      momentPolynomial K (thetaMoment T) s := by
  simp_rw [thetaTaylorDensity_eq_sum]
  rw [intervalIntegral.integral_finsetSum]
  · unfold momentPolynomial thetaMoment
    simp only [intervalIntegral.integral_mul_const]
  · intro k hk
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    intro t ht
    exact ((momentDensity_continuousAt k t (zero_lt_one.trans_le ht.1)).mul
      continuousAt_const).continuousWithinAt

def compactExpRadius (R T : ℝ) : ℝ := R*T/2

def compactTaylorRadius (R T : ℝ) (K : ℕ) : ℝ :=
  8*(T-1)*(compactExpRadius R T)^K/(K.factorial : ℝ)

/-- The pinned exponential theorem gives a factorial remainder when
K+1 is at least twice the maximum exponential argument. -/
theorem THETA_EXP_TAYLOR_ERROR
    (R T : ℝ) (hR : 0≤R) (hT : 1≤T)
    (K : ℕ) (hK : compactExpRadius R T/((K+1 : ℕ) : ℝ)≤1/2)
    (s : ℂ) (hs : ‖s‖≤R) (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) T) :
    ‖thetaExp s t-thetaTaylor K s t‖≤
      2*(compactExpRadius R T)^K/(K.factorial : ℝ) := by
  let z := s*((Real.log t/2 : ℝ) : ℂ)
  have ht0 : 0<t := zero_lt_one.trans_le ht.1
  have hl : 0≤Real.log t := Real.log_nonneg ht.1
  have hu : Real.log t≤T := by
    linarith [Real.log_le_sub_one_of_pos ht0,ht.2]
  have hz : ‖z‖≤compactExpRadius R T := by
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤Real.log t/2)]
    unfold compactExpRadius
    calc
      _ ≤ R*(T/2) := mul_le_mul hs (by linarith) (by positivity) hR
      _ = _ := by ring
  have hn : ‖z‖/((K+1 : ℕ) : ℝ)≤1/2 :=
    (div_le_div_of_nonneg_right hz (by positivity)).trans hK
  have he := Complex.exp_bound' (x := z) (n := K) (by simpa using hn)
  have hp := pow_le_pow_left₀ (norm_nonneg z) hz K
  change ‖Complex.exp z-expTaylor K z‖≤_
  unfold expTaylor
  calc
    _ ≤ ‖z‖^K/(K.factorial : ℝ)*2 := he
    _ ≤ (compactExpRadius R T)^K/(K.factorial : ℝ)*2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity)) (by norm_num)
    _ = _ := by ring

theorem THETA_DENSITY_TAYLOR_ERROR
    (R T : ℝ) (hR : 0≤R) (hT : 1≤T)
    (K : ℕ) (hK : compactExpRadius R T/((K+1 : ℕ) : ℝ)≤1/2)
    (s : ℂ) (hs : ‖s‖≤R) (hRef : ‖1-s‖≤R)
    (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) T) :
    ‖thetaIntegrand s t-thetaTaylorDensity K s t‖≤
      8*(compactExpRadius R T)^K/(K.factorial : ℝ) := by
  have he := THETA_EXP_TAYLOR_ERROR R T hR hT K hK s hs t ht
  have hf := THETA_EXP_TAYLOR_ERROR R T hR hT K hK (1-s) hRef t ht
  unfold thetaIntegrand thetaTaylorDensity
  rw [← mul_sub,norm_mul]
  rw [show thetaExp s t+thetaExp (1-s) t-
      (thetaTaylor K s t+thetaTaylor K (1-s) t) =
      (thetaExp s t-thetaTaylor K s t)+
        (thetaExp (1-s) t-thetaTaylor K (1-s) t) by ring]
  calc
    _ ≤ 2*(2*(compactExpRadius R T)^K/(K.factorial : ℝ)+
        2*(compactExpRadius R T)^K/(K.factorial : ℝ)) :=
      mul_le_mul (THETA_PREFACTOR_LE_TWO t ht.1)
        ((norm_add_le _ _).trans (add_le_add he hf)) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem thetaIntegrand_intervalIntegrable (s : ℂ) (T : ℝ) (hT : 1≤T) :
    IntervalIntegrable (thetaIntegrand s) volume 1 T := by
  apply ContinuousOn.intervalIntegrable_of_Icc hT
  intro t ht
  have ht0 : 0<t := zero_lt_one.trans_le ht.1
  have hc := thetaPrefactor_continuousAt t ht0
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
  unfold thetaIntegrand thetaExp
  apply ContinuousAt.continuousWithinAt
  fun_prop

theorem thetaTaylorDensity_intervalIntegrable (K : ℕ) (s : ℂ)
    (T : ℝ) (hT : 1≤T) :
    IntervalIntegrable (thetaTaylorDensity K s) volume 1 T := by
  apply ContinuousOn.intervalIntegrable_of_Icc hT
  intro t ht
  have ht0 : 0<t := zero_lt_one.trans_le ht.1
  have hc := thetaPrefactor_continuousAt t ht0
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
  unfold thetaTaylorDensity thetaTaylor expTaylor
  apply ContinuousAt.continuousWithinAt
  fun_prop

theorem THETA_COMPACT_TAYLOR_INTEGRAL_ERROR
    (R T : ℝ) (hR : 0≤R) (hT : 1≤T)
    (K : ℕ) (hK : compactExpRadius R T/((K+1 : ℕ) : ℝ)≤1/2)
    (s : ℂ) (hs : ‖s‖≤R) (hRef : ‖1-s‖≤R) :
    ‖(∫ t in (1 : ℝ)..T, thetaIntegrand s t)-
        momentPolynomial K (thetaMoment T) s‖≤compactTaylorRadius R T K := by
  rw [← THETA_TAYLOR_INTEGRAL_EQ_MOMENT_POLYNOMIAL T hT K s,
    ← intervalIntegral.integral_sub
      (thetaIntegrand_intervalIntegrable s T hT)
      (thetaTaylorDensity_intervalIntegrable K s T hT)]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 : ℝ)) (b := T)
    (C := 8*(compactExpRadius R T)^K/(K.factorial : ℝ))
    (f := fun t => thetaIntegrand s t-thetaTaylorDensity K s t)
    (fun t ht => by
      have ht' : t ∈ Set.Ioc (1 : ℝ) T := by
        simpa only [Set.uIoc_of_le hT] using ht
      exact THETA_DENSITY_TAYLOR_ERROR R T hR hT K hK s hs hRef t
        (Set.Ioc_subset_Icc_self ht'))
  rw [abs_of_nonneg (sub_nonneg.mpr hT)] at he
  unfold compactTaylorRadius
  exact he.trans_eq (by ring)

theorem thetaIntegral_split (s : ℂ) (T : ℝ) (hT : 1≤T) :
    (∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t) =
      (∫ t in (1 : ℝ)..T, thetaIntegrand s t)+
        (∫ t in Set.Ioi T, thetaIntegrand s t) := by
  have hu : Set.Ioc (1 : ℝ) T ∪ Set.Ioi T = Set.Ioi 1 := by
    ext t
    simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hT.trans_lt h
    · intro h
      by_cases ht : t≤T
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  have hd : Disjoint (Set.Ioc (1 : ℝ) T) (Set.Ioi T) := by
    apply Set.disjoint_left.mpr
    intro t ht hv
    exact not_lt_of_ge ht.2 hv
  rw [← hu,intervalIntegral.integral_of_le hT]
  exact setIntegral_union hd measurableSet_Ioi
    ((thetaIntegrand_integrable s).mono_set (fun _ ht => ht.1))
    ((thetaIntegrand_integrable s).mono_set (Set.Ioi_subset_Ioi hT))

def coefficientRadius (R : ℝ) (K : ℕ) (e : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, 2*e k*R^k

theorem MOMENT_COEFFICIENT_ERROR
    (R T : ℝ) (hR : 0≤R) (K : ℕ) (c : ℕ → ℂ) (e : ℕ → ℝ)
    (he : ∀ k ∈ Finset.range K, ‖c k-thetaMoment T k‖≤e k)
    (s : ℂ) (hs : ‖s‖≤R) (hRef : ‖1-s‖≤R) :
    ‖momentPolynomial K c s-momentPolynomial K (thetaMoment T) s‖≤
      coefficientRadius R K e := by
  unfold momentPolynomial coefficientRadius
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => by
    rw [← sub_mul,norm_mul]
    have hpow : ‖s^k+(1-s)^k‖≤2*R^k := by
      have h := norm_add_le (s^k) ((1-s)^k)
      rw [norm_pow,norm_pow] at h
      exact h.trans (by
        have h1 := pow_le_pow_left₀ (norm_nonneg s) hs k
        have h2 := pow_le_pow_left₀ (norm_nonneg (1-s)) hRef k
        linarith only [h1,h2])
    have he0 := (norm_nonneg _).trans (he k hk)
    calc
      _ ≤ e k*(2*R^k) := mul_le_mul (he k hk) hpow (norm_nonneg _) he0
      _ = _ := by ring))

def xiApproxRadius (B : ℕ) (R T : ℝ) (K : ℕ) (e : ℕ → ℝ) : ℝ :=
  R^2/2*(2*thetaMassConstant B*Real.exp (-T/2)+
    compactTaylorRadius R T K+coefficientRadius R K e)

/-- The actual finite polynomial with independently enclosed moments
supplies a uniform Xi error on a norm and real-part constrained region. -/
theorem XI_THETA_POLYNOMIAL_UNIFORM_ERROR
    (B : ℕ) (R T : ℝ) (hR : 0≤R) (hT : 1≤T)
    (K : ℕ) (hK : compactExpRadius R T/((K+1 : ℕ) : ℝ)≤1/2)
    (c : ℕ → ℂ) (e : ℕ → ℝ)
    (he : ∀ k ∈ Finset.range K, ‖c k-thetaMoment T k‖≤e k)
    (s : ℂ) (hs : ‖s‖≤R) (hRef : ‖1-s‖≤R)
    (hRe : s.re≤2*(B : ℝ)) (hReRef : (1-s).re≤2*(B : ℝ)) :
    ‖xiPolynomial K c s-principalXi s‖≤xiApproxRadius B R T K e := by
  have hTail := THETA_INTEGRAL_TAIL_BOUND s B T hT hRe hReRef
  have hComp := THETA_COMPACT_TAYLOR_INTEGRAL_ERROR R T hR hT K hK s hs hRef
  have hCoeff := MOMENT_COEFFICIENT_ERROR R T hR K c e he s hs hRef
  have hsum :
      ‖momentPolynomial K c s-(∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t)‖≤
        2*thetaMassConstant B*Real.exp (-T/2)+compactTaylorRadius R T K+
          coefficientRadius R K e := by
    rw [thetaIntegral_split s T hT]
    rw [show momentPolynomial K c s-
        ((∫ t in (1 : ℝ)..T, thetaIntegrand s t)+
          (∫ t in Set.Ioi T, thetaIntegrand s t)) =
        (momentPolynomial K c s-momentPolynomial K (thetaMoment T) s)-
          (((∫ t in (1 : ℝ)..T, thetaIntegrand s t)-
            momentPolynomial K (thetaMoment T) s)+
            (∫ t in Set.Ioi T, thetaIntegrand s t)) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add hCoeff
      ((norm_add_le _ _).trans (add_le_add hComp hTail))).trans_eq (by ring))
  have hcoef : ‖s*(s-1)/2‖≤R^2/2 := by
    rw [norm_div,norm_mul,show s-1=-(1-s) by ring,norm_neg]
    simpa only [Complex.norm_two,pow_two] using
      div_le_div_of_nonneg_right
        (mul_le_mul hs hRef (norm_nonneg _) hR) (by norm_num : (0 : ℝ)≤2)
  rw [PRINCIPAL_XI_THETA_INTEGRAL]
  unfold xiPolynomial xiApproxRadius
  rw [show (1/2 : ℂ)+(s*(s-1)/2)*momentPolynomial K c s-
      (1/2+(s*(s-1)/2)*(∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t)) =
      (s*(s-1)/2)*(momentPolynomial K c s-
        (∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t)) by ring,norm_mul]
  exact mul_le_mul hcoef hsum (norm_nonneg _) (by positivity)

end MasterPackage.WeilXiThetaPolynomialV50
