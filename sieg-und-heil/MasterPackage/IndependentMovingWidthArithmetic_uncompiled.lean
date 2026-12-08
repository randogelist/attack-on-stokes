import MasterPackage.IndependentMovingWidthScalars_uncompiled
import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators Interval

namespace MasterPackage.IndependentMovingWidthArithmetic

open LanglandsAssembly AHVRPNTSharpCutoff
open AHVRPNTFixedTailArithmeticIdentity AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailPrincipalCellIdentity
open IndependentBoundaryGapEstimate IndependentMovingWidthScalars

/-! SOURCE PREPARED / UNCOMPILED. No new axiom.
All bounds below concern the actual finite prime sums and continuous pole
subtraction. No zero-free region, derivative cancellation or sharp
reconstruction assumption is used. -/

theorem rpow_damping_diff (x b c : ℝ) (hx : 1≤x) (hbc : b≤c) :
    |x^(-b)-x^(-c)| ≤ (c-b)*Real.log x*Real.exp (-b*Real.log x) := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  rw [Real.rpow_def_of_pos hx0 (-b),Real.rpow_def_of_pos hx0 (-c)]
  rw [show Real.log x * (-b) = -b * Real.log x by ring,
    show Real.log x * (-c) = -c * Real.log x by ring]
  exact HORIZONTAL_DAMPING_DIFFERENCE (Real.log x) b c (Real.log_nonneg hx) hbc

theorem inv_sqrt_step_le (n : ℕ) :
    (Real.sqrt ((n+1 : ℕ) : ℝ))⁻¹ ≤
      2*(Real.sqrt ((n+1 : ℕ) : ℝ)-Real.sqrt (n : ℝ)) := by
  let a := Real.sqrt (n:ℝ)
  let b := Real.sqrt ((n+1 : ℕ):ℝ)
  have ha : a^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have hb : b^2=(n:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      Real.sq_sqrt (show 0≤((n+1 : ℕ):ℝ) by positivity)
  have hb0 : 0<b := Real.sqrt_pos.2 (by positivity)
  change b⁻¹≤2*(b-a)
  rw [←one_div]
  apply (div_le_iff₀ hb0).mpr
  nlinarith only [ha,hb,sq_nonneg (b-a)]

/-- Prime-term horizontal drift at a fixed positive index. -/
theorem TERM_HORIZONTAL_DRIFT
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) (b c t : ℝ) (hb : 0<b) (hbc : b≤c) :
    ‖LSeries.term (twistCoeff χ) (point b t) (n+1)-
      LSeries.term (twistCoeff χ) (point c t) (n+1)‖ ≤
      ((c-b)*(4/b^2))*(Real.sqrt ((n+1 : ℕ):ℝ))⁻¹ := by
  let x : ℝ := ((n+1 : ℕ):ℝ)
  let l := Real.log x
  have hx : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤n+1 by omega)
  have hl : 0≤l := Real.log_nonneg hx
  have hs : 0<Real.sqrt x := Real.sqrt_pos.2 (zero_lt_one.trans_le hx)
  rw [term_point_eq_powerWeight_mul_critical χ b t n,
    term_point_eq_powerWeight_mul_critical χ c t n,←sub_mul,norm_mul]
  unfold powerWeight
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |x^(-b)-x^(-c)|*‖LSeries.term (twistCoeff χ) (criticalPoint t) (n+1)‖≤_
  have hd := rpow_damping_diff x b c hx hbc
  have ht := critical_term_norm_le χ (n+1) (by omega) t
  change ‖LSeries.term (twistCoeff χ) (criticalPoint t) (n+1)‖≤l/Real.sqrt x at ht
  calc
    _ ≤ ((c-b)*l*Real.exp (-b*l))*(l/Real.sqrt x) :=
      mul_le_mul hd ht (norm_nonneg _) (by positivity)
    _ = (c-b)*(l^2*Real.exp (-b*l))*(Real.sqrt x)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (LOG_SQUARE_DAMPED_LE l b hl hb)
        (sub_nonneg.mpr hbc)) (inv_nonneg.mpr hs.le)

theorem PRIME_SUM_HORIZONTAL_DRIFT
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : ℕ) (b c t : ℝ) (hb : 0<b) (hbc : b≤c) :
    ‖primeSum χ A (point b t)-primeSum χ A (point c t)‖ ≤
      2*Real.sqrt (A:ℝ)*((c-b)*(4/b^2)) := by
  let C := (c-b)*(4/b^2)
  have hC : 0≤C := by positivity
  induction A with
  | zero => simp [primeSum,LSeries.term_zero]
  | succ A ih =>
    have hstep := TERM_HORIZONTAL_DRIFT χ A b c t hb hbc
    have hstep' := hstep.trans (mul_le_mul_of_nonneg_left (inv_sqrt_step_le A) hC)
    have hEq : primeSum χ (A+1) (point b t)-primeSum χ (A+1) (point c t) =
        (primeSum χ A (point b t)-primeSum χ A (point c t))+
        (LSeries.term (twistCoeff χ) (point b t) (A+1)-
          LSeries.term (twistCoeff χ) (point c t) (A+1)) := by
      have h1 := primeSum_succ_sub χ A (point b t)
      have h2 := primeSum_succ_sub χ A (point c t)
      linear_combination h1-h2
    rw [Nat.succ_eq_add_one,hEq]
    change ‖_+_‖≤2*Real.sqrt ((A+1 : ℕ):ℝ)*C
    exact (norm_add_le _ _).trans (by
      change ‖primeSum χ A (point b t)-primeSum χ A (point c t)‖≤2*Real.sqrt (A:ℝ)*C at ih
      change ‖LSeries.term (twistCoeff χ) (point b t) (A+1)-
        LSeries.term (twistCoeff χ) (point c t) (A+1)‖≤
        C*(2*(Real.sqrt ((A+1 : ℕ):ℝ)-Real.sqrt (A:ℝ))) at hstep'
      linarith only [ih,hstep'])

theorem cpow_horizontal_drift (x b c t : ℝ)
    (hx : 1≤x) (hb : 0<b) (hbc : b≤c) :
    ‖(x:ℂ)^(-(point b t))-(x:ℂ)^(-(point c t))‖ ≤
      ((c-b)/b)*x^(-(1/2:ℝ)) := by
  have hx0 := zero_lt_one.trans_le hx
  rw [cpow_point_factor x b t hx0,cpow_point_factor x c t hx0,←sub_mul,
    norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    norm_cpow_neg_criticalPoint x t hx0]
  have h := rpow_damping_diff x b c hx hbc
  have hd := mul_le_mul_of_nonneg_left
    (LOG_DAMPED_LE (Real.log x) b (Real.log_nonneg hx) hb) (sub_nonneg.mpr hbc)
  have he : |x^(-b)-x^(-c)|≤(c-b)/b := by
    calc
      _≤_ := h
      _=(c-b)*(Real.log x*Real.exp (-b*Real.log x)) := by ring
      _≤(c-b)*(1/b) := hd
      _=_ := by ring
  exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx0.le _)

theorem positive_interval_cpow_integrable (A : ℕ) (hA : 1≤A) (s : ℂ) :
    IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume 1 (A:ℝ) := by
  apply intervalIntegral.intervalIntegrable_cpow
  right
  rw [uIcc_of_le (by exact_mod_cast hA : (1:ℝ)≤A)]
  simp

theorem PRINCIPAL_INTEGRAL_HORIZONTAL_DRIFT
    (A : ℕ) (hA : 1≤A) (b c t : ℝ) (hb : 0<b) (hbc : b≤c) :
    ‖(∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point b t)))-
      (∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point c t)))‖ ≤
      2*Real.sqrt (A:ℝ)*((c-b)/b) := by
  have ha : (1:ℝ)≤A := by exact_mod_cast hA
  have hC : 0≤(c-b)/b := div_nonneg (sub_nonneg.mpr hbc) hb.le
  rw [←intervalIntegral.integral_sub
    (positive_interval_cpow_integrable A hA (point b t))
    (positive_interval_cpow_integrable A hA (point c t))]
  have hi : IntervalIntegrable (fun x : ℝ => x^(-(1/2:ℝ))) volume 1 (A:ℝ) :=
    (continuousOn_id.rpow_const (fun x hx => Or.inl (by
      rw [uIcc_of_le ha] at hx
      linarith [hx.1] : x≠0))).intervalIntegrable
  calc
    _ ≤ ∫ x in (1:ℝ)..(A:ℝ), ((c-b)/b)*x^(-(1/2:ℝ)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le ha _ (hi.const_mul _)
      exact Eventually.of_forall (fun x hx => cpow_horizontal_drift x b c t hx.1.le hb hbc)
    _ = ((c-b)/b)*(2*(Real.sqrt (A:ℝ)-1)) := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (r:= -(1/2:ℝ))
        (Or.inl (by norm_num))]
      norm_num [←Real.sqrt_eq_rpow]
      <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left
        (show 2*(Real.sqrt (A:ℝ)-1)≤2*Real.sqrt (A:ℝ) by linarith) hC
      nlinarith only [hh]

theorem CORRECTED_SUM_HORIZONTAL_DRIFT
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : ℕ) (hA : 1≤A) (b c t : ℝ) (hb : 0<b) (hbc : b≤c) :
    ‖correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)‖ ≤
      2*Real.sqrt (A:ℝ)*((c-b)*(4/b^2+1/b)) := by
  have hp := PRIME_SUM_HORIZONTAL_DRIFT χ A b c t hb hbc
  have hi := PRINCIPAL_INTEGRAL_HORIZONTAL_DRIFT A hA b c t hb hbc
  unfold correctedPrimeSum
  by_cases hq : q=1
  · simp only [if_pos hq]
    rw [show (primeSum χ A (point b t)-
        (∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point b t))))-
        (primeSum χ A (point c t)-
        (∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point c t)))) =
      (primeSum χ A (point b t)-primeSum χ A (point c t))-
        ((∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point b t)))-
          (∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point c t)))) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [hp,hi])
  · simp only [if_neg hq,sub_zero]
    exact hp.trans (by
      have hn : 0≤2*Real.sqrt (A:ℝ)*((c-b)/b) := by positivity
      nlinarith only [hn])

/-- Pointwise finite cutoff increment at one fixed displacement b. -/
theorem CORRECTED_SUM_STEP_ON_BLOCK
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A X n : ℕ) (hA : 1≤A) (han : A≤n) (hnX : n+1≤X)
    (b t : ℝ) (hb : 0≤b) :
    ‖correctedPrimeSum χ (n+1) (point b t)-correctedPrimeSum χ n (point b t)‖ ≤
      (Real.log (X:ℝ)+1)*Real.exp (-b*Real.log (A:ℝ))/Real.sqrt (A:ℝ) := by
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hs := Real.sqrt_pos.2 ha
  have hlog : Real.log ((n+1 : ℕ):ℝ)≤Real.log (X:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hnX)
  have hln : 0≤Real.log ((n+1 : ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤n+1 by omega))
  have hs' : Real.sqrt (A:ℝ)≤Real.sqrt ((n+1 : ℕ):ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show A≤n+1 by omega))
  have hpow (x : ℝ) (hx : (A:ℝ)≤x) :
      x^(-b)≤Real.exp (-b*Real.log (A:ℝ)) := by
    rw [Real.rpow_def_of_pos (ha.trans_le hx)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.log_le_log ha hx) (neg_nonpos.mpr hb)
  have hterm : ‖LSeries.term (twistCoeff χ) (point b t) (n+1)‖ ≤
      Real.log (X:ℝ)*Real.exp (-b*Real.log (A:ℝ))/Real.sqrt (A:ℝ) := by
    rw [term_point_eq_powerWeight_mul_critical χ b t n,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (powerWeight_nonneg b n)]
    have hw : powerWeight b n≤Real.exp (-b*Real.log (A:ℝ)) := by
      exact hpow _ (by exact_mod_cast (show A≤n+1 by omega))
    have ht := (critical_term_norm_le χ (n+1) (by omega) t).trans
      ((div_le_div_of_nonneg_left hln hs hs').trans
        (div_le_div_of_nonneg_right hlog hs.le))
    calc
      _≤Real.exp (-b*Real.log (A:ℝ))*(Real.log (X:ℝ)/Real.sqrt (A:ℝ)) :=
        mul_le_mul hw ht (norm_nonneg _) (Real.exp_pos _).le
      _=_ := by ring
  have hcell : ‖(∫ x in (n:ℝ)..((n+1 : ℕ):ℝ),(x:ℂ)^(-(point b t)))‖ ≤
      Real.exp (-b*Real.log (A:ℝ))/Real.sqrt (A:ℝ) := by
    have hn : (n:ℝ)≤((n+1 : ℕ):ℝ) := by norm_num
    have hpoint : ∀ x∈uIoc (n:ℝ) ((n+1 : ℕ):ℝ),
        ‖(x:ℂ)^(-(point b t))‖≤Real.exp (-b*Real.log (A:ℝ))/Real.sqrt (A:ℝ) := by
      intro x hx
      rw [uIoc_of_le hn] at hx
      have hax : (A:ℝ)≤x := (by exact_mod_cast han : (A:ℝ)≤n).trans hx.1.le
      have hx0 := ha.trans_le hax
      rw [cpow_point_factor x b t hx0,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _),norm_cpow_neg_criticalPoint x t hx0]
      have hhalf := Real.rpow_le_rpow_of_nonpos ha hax (by norm_num : -(1/2:ℝ)≤0)
      rw [Real.rpow_neg ha.le,←Real.sqrt_eq_rpow] at hhalf
      exact (mul_le_mul (hpow x hax) hhalf (Real.rpow_nonneg hx0.le _)
        (Real.exp_pos _).le).trans_eq (by rw [div_eq_mul_inv])
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    convert hh using 1 <;> push_cast <;> ring_nf <;> norm_num
  change ‖correctedIncrement χ n (point b t)‖≤_
  rw [correctedIncrement_eq_term_sub_cell χ n (hA.trans han)]
  apply (norm_sub_le _ _).trans
  have hpole : ‖(if q=1 then ∫ x in (n:ℝ)..((n+1 : ℕ):ℝ),
      (x:ℂ)^(-(point b t)) else 0)‖≤Real.exp (-b*Real.log (A:ℝ))/Real.sqrt (A:ℝ) := by
    split_ifs
    · exact hcell
    · rw [norm_zero]; positivity
  exact (add_le_add hterm hpole).trans_eq (by ring)

theorem CORRECTED_SUM_CUTOFF_DRIFT
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A X : ℕ) (hA : 1≤A) (hAX : A≤X)
    (b t : ℝ) (hb : 0≤b) :
    ‖correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point b t)‖ ≤
      ((X:ℝ)-(A:ℝ))*((Real.log (X:ℝ)+1)*
        Real.exp (-b*Real.log (A:ℝ))/Real.sqrt (A:ℝ)) := by
  let C := (Real.log (X:ℝ)+1)*Real.exp (-b*Real.log (A:ℝ))/Real.sqrt (A:ℝ)
  have hh : ∀ k : ℕ, A+k≤X →
      ‖correctedPrimeSum χ (A+k) (point b t)-correctedPrimeSum χ A (point b t)‖≤(k:ℝ)*C := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hstep := CORRECTED_SUM_STEP_ON_BLOCK χ A X (A+k) hA (by omega) (by omega) b t hb
      have hprev := ih (by omega : A+k≤X)
      have he : correctedPrimeSum χ (A+k+1) (point b t)-correctedPrimeSum χ A (point b t) =
          (correctedPrimeSum χ (A+k+1) (point b t)-correctedPrimeSum χ (A+k) (point b t))+
          (correctedPrimeSum χ (A+k) (point b t)-correctedPrimeSum χ A (point b t)) := by ring
      rw [Nat.add_succ,Nat.cast_succ,he]
      exact (norm_add_le _ _).trans (by
        change ‖correctedPrimeSum χ (A+k+1) (point b t)-
          correctedPrimeSum χ (A+k) (point b t)‖≤C at hstep
        linarith only [hstep,hprev])
  have ht := hh (X-A) (by omega)
  rw [show A+(X-A)=X by omega,Nat.cast_sub hAX] at ht
  exact ht

#print axioms CORRECTED_SUM_HORIZONTAL_DRIFT
#print axioms CORRECTED_SUM_CUTOFF_DRIFT

end MasterPackage.IndependentMovingWidthArithmetic
