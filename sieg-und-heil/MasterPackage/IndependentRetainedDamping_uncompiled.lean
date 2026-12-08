import MasterPackage.IndependentMovingWidthArithmetic_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators Interval

namespace MasterPackage.IndependentRetainedDamping

open LanglandsAssembly AHVRPNTSharpCutoff
open AHVRPNTFixedTailArithmeticIdentity AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailPrincipalCellIdentity
open IndependentBoundaryGapEstimate IndependentMovingWidthScalars
open IndependentMovingWidthArithmetic

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Retain the factor A^(-b) when estimating the horizontal change of the
actual finite prime response. For 0 <= b <= 1/4, the elementary envelope
x^(-1/2-b) <= A^(1/4-b) x^(-3/4) on 1 <= x <= A is sufficient.
Summing or integrating x^(-3/4) costs at most 4 A^(1/4).
No cancellation estimate for the prime terms is assumed.
-/

theorem quarter_pow_four (x : ℝ) (hx : 0 ≤ x) :
    (x^(1/4:ℝ))^4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem inv_quarter_cube (x : ℝ) (hx : 0 ≤ x) :
    x^(-(3/4:ℝ)) = ((x^(1/4:ℝ))^3)⁻¹ := by
  rw [← Real.rpow_mul_natCast hx]
  rw [show (1/4:ℝ)*(3:ℝ)=3/4 by ring, Real.rpow_neg hx]

/-- Discrete integration bound, including the first positive index. -/
theorem inverse_three_quarter_step (n : ℕ) :
    ((n+1:ℕ):ℝ)^(-(3/4:ℝ)) ≤
      4*(((n+1:ℕ):ℝ)^(1/4:ℝ)-(n:ℝ)^(1/4:ℝ)) := by
  let a := (n:ℝ)^(1/4:ℝ)
  let b := ((n+1:ℕ):ℝ)^(1/4:ℝ)
  have ha : 0≤a := Real.rpow_nonneg (by positivity) _
  have hb : 0<b := Real.rpow_pos_of_pos (by positivity) _
  have hab : a≤b := Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by norm_num)
  have ha4 : a^4=(n:ℝ) := quarter_pow_four _ (by positivity)
  have hb4 : b^4=(n:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quarter_pow_four ((n+1:ℕ):ℝ) (by positivity)
  have h1 : a*b^2≤b^3 := by
    have h := mul_le_mul_of_nonneg_right hab (sq_nonneg b)
    nlinarith only [h]
  have h2 : a^2*b≤b^3 := by
    have h := mul_le_mul hab hab ha hb.le
    have h' := mul_le_mul_of_nonneg_right h hb.le
    nlinarith only [h']
  have h3 : a^3≤b^3 := by
    have h := mul_le_mul hab hab ha hb.le
    have h' := mul_le_mul h hab ha (sq_nonneg b)
    nlinarith only [h']
  have hsum : b^3+b^2*a+b*a^2+a^3≤4*b^3 := by
    linarith only [h1,h2,h3]
  have ht := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hab)
  rw [inv_quarter_cube _ (by positivity)]
  change (b^3)⁻¹≤4*(b-a)
  rw [←one_div]
  apply (div_le_iff₀ (pow_pos hb 3)).mpr
  nlinarith only [ht,ha4,hb4]

theorem INVERSE_THREE_QUARTER_PREFIX (A : ℕ) :
    (∑ n ∈ Finset.range (A+1), (n:ℝ)^(-(3/4:ℝ))) ≤ 4*(A:ℝ)^(1/4:ℝ) := by
  induction A with
  | zero => norm_num [Real.zero_rpow (by norm_num : -(3/4:ℝ)≠0),
      Real.zero_rpow (by norm_num : (1/4:ℝ)≠0)]
  | succ A ih =>
    rw [Nat.succ_eq_add_one,Finset.sum_range_succ]
    have h := inverse_three_quarter_step A
    linarith only [ih,h]

/-- The nonnegative exponent 1/4-b moves the damping factor to the
right endpoint, leaving a summable finite-power envelope. -/
theorem DAMPED_POWER_ENVELOPE (x A b : ℝ)
    (hx : 1≤x) (hxA : x≤A) (hb : b≤1/4) :
    x^(-(1/2:ℝ)-b) ≤ A^((1/4:ℝ)-b)*x^(-(3/4:ℝ)) := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  rw [show -(1/2:ℝ)-b=(1/4-b)+(-(3/4:ℝ)) by ring,Real.rpow_add hx0]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hx0.le hxA (sub_nonneg.mpr hb))
    (Real.rpow_nonneg hx0.le _)

theorem powerEndpoint_product (A b : ℝ) (hA : 0<A) :
    A^(1/4-b:ℝ)*A^(1/4:ℝ)=Real.sqrt A*Real.exp (-b*Real.log A) := by
  rw [←Real.rpow_add hA,show (1/4-b:ℝ)+1/4=1/2+(-b) by ring,
    Real.rpow_add hA,←Real.sqrt_eq_rpow,Real.rpow_def_of_pos hA (-b)]
  rw [show Real.log A * (-b) = -b * Real.log A by ring]

/-- Literal term difference, now retaining the entire damping factor. -/
theorem TERM_DRIFT_RETAINED_DAMPING
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n A : ℕ) (hn : 0<n) (hnA : n≤A) (b c t : ℝ)
    (hb : b≤1/4) (hbc : b≤c) :
    ‖LSeries.term (twistCoeff χ) (point b t) n-
      LSeries.term (twistCoeff χ) (point c t) n‖ ≤
      ((c-b)*(Real.log (A:ℝ))^2*(A:ℝ)^(1/4-b:ℝ))*
        (n:ℝ)^(-(3/4:ℝ)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let x : ℝ := ((k+1:ℕ):ℝ)
  have hx : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤k+1 by omega)
  have hxA : x≤(A:ℝ) := by exact_mod_cast hnA
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hlog := Real.log_le_log hx0 hxA
  have hlog0 := Real.log_nonneg hx
  have hlog2 : (Real.log x)^2≤(Real.log (A:ℝ))^2 := by
    have h := mul_le_mul hlog hlog hlog0 (hlog0.trans hlog)
    nlinarith only [h]
  rw [term_point_eq_powerWeight_mul_critical χ b t k,
    term_point_eq_powerWeight_mul_critical χ c t k,←sub_mul,norm_mul]
  unfold powerWeight
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |x^(-b)-x^(-c)|*‖LSeries.term (twistCoeff χ) (criticalPoint t) (k+1)‖≤_
  have hd := rpow_damping_diff x b c hx hbc
  have ht := critical_term_norm_le χ (k+1) (by omega) t
  change ‖LSeries.term (twistCoeff χ) (criticalPoint t) (k+1)‖≤Real.log x/Real.sqrt x at ht
  have he : Real.exp (-b*Real.log x)/Real.sqrt x=x^(-(1/2:ℝ)-b) := by
    rw [show -(1/2:ℝ)-b=(-b)+(-(1/2:ℝ)) by ring,Real.rpow_add hx0,
      Real.rpow_neg hx0.le,←Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx0 (-b)]
    rw [show Real.log x * (-b) = -b*Real.log x by ring,div_eq_mul_inv]
  calc
    _ ≤ ((c-b)*Real.log x*Real.exp (-b*Real.log x))*
        (Real.log x/Real.sqrt x) := mul_le_mul hd ht (norm_nonneg _) (by positivity)
    _ = (c-b)*(Real.log x)^2*x^(-(1/2:ℝ)-b) := by rw [←he]; ring
    _ ≤ (c-b)*(Real.log (A:ℝ))^2*
          ((A:ℝ)^(1/4-b:ℝ)*x^(-(3/4:ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog2 (sub_nonneg.mpr hbc))
        (DAMPED_POWER_ENVELOPE x A b hx hxA hb) (Real.rpow_nonneg hx0.le _) (by positivity)
    _ = _ := by ring

theorem PRIME_DRIFT_RETAINED_DAMPING
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : ℕ) (hA : 1≤A) (b c t : ℝ) (hb : b≤1/4) (hbc : b≤c) :
    ‖primeSum χ A (point b t)-primeSum χ A (point c t)‖ ≤
      4*(c-b)*(Real.log (A:ℝ))^2*Real.sqrt (A:ℝ)*Real.exp (-b*Real.log (A:ℝ)) := by
  let C := (c-b)*(Real.log (A:ℝ))^2*(A:ℝ)^(1/4-b:ℝ)
  have hC : 0≤C := mul_nonneg (mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg _))
    (Real.rpow_nonneg (by positivity) _)
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  unfold primeSum
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.range (A+1), ‖LSeries.term (twistCoeff χ) (point b t) n-
        LSeries.term (twistCoeff χ) (point c t) n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (A+1), C*(n:ℝ)^(-(3/4:ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hz : n=0
      · subst n
        simp only [LSeries.term_zero,sub_self,norm_zero]
        exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
      · exact TERM_DRIFT_RETAINED_DAMPING χ n A (Nat.pos_of_ne_zero hz)
          (by have := Finset.mem_range.mp hn; omega) b c t hb hbc
    _ = C*(∑ n ∈ Finset.range (A+1), (n:ℝ)^(-(3/4:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ C*(4*(A:ℝ)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (INVERSE_THREE_QUARTER_PREFIX A) hC
    _ = _ := by
      dsimp [C]
      rw [show (c-b)*(Real.log (A:ℝ))^2*(A:ℝ)^(1/4-b:ℝ)*(4*(A:ℝ)^(1/4:ℝ)) =
        4*(c-b)*(Real.log (A:ℝ))^2*((A:ℝ)^(1/4-b:ℝ)*(A:ℝ)^(1/4:ℝ)) by ring,
        powerEndpoint_product (A:ℝ) b ha]
      ring

theorem PRINCIPAL_DRIFT_RETAINED_DAMPING
    (A : ℕ) (hA : 1≤A) (b c t : ℝ) (hb : b≤1/4) (hbc : b≤c) :
    ‖(∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point b t)))-
      (∫ x in (1:ℝ)..(A:ℝ),(x:ℂ)^(-(point c t)))‖ ≤
      4*(c-b)*Real.log (A:ℝ)*Real.sqrt (A:ℝ)*Real.exp (-b*Real.log (A:ℝ)) := by
  let C := (c-b)*Real.log (A:ℝ)*(A:ℝ)^(1/4-b:ℝ)
  have ha : (1:ℝ)≤A := by exact_mod_cast hA
  have ha0 : 0<(A:ℝ) := zero_lt_one.trans_le ha
  have hC : 0≤C := mul_nonneg (mul_nonneg (sub_nonneg.mpr hbc) (Real.log_nonneg ha))
    (Real.rpow_nonneg ha0.le _)
  have hpt (x : ℝ) (hx : 1≤x) (hxA : x≤(A:ℝ)) :
      ‖(x:ℂ)^(-(point b t))-(x:ℂ)^(-(point c t))‖≤C*x^(-(3/4:ℝ)) := by
    have hx0 := zero_lt_one.trans_le hx
    rw [cpow_point_factor x b t hx0,cpow_point_factor x c t hx0,←sub_mul,
      norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      norm_cpow_neg_criticalPoint x t hx0]
    calc
      _≤((c-b)*Real.log x*Real.exp (-b*Real.log x))*x^(-(1/2:ℝ)) :=
        mul_le_mul_of_nonneg_right (rpow_damping_diff x b c hx hbc) (Real.rpow_nonneg hx0.le _)
      _=(c-b)*Real.log x*x^(-(1/2:ℝ)-b) := by
        rw [show -(1/2:ℝ)-b=(-b)+(-(1/2:ℝ)) by ring,Real.rpow_add hx0,
          Real.rpow_def_of_pos hx0 (-b)]
        rw [show Real.log x*(-b)=-b*Real.log x by ring]
        ring
      _≤(c-b)*Real.log (A:ℝ)*((A:ℝ)^(1/4-b:ℝ)*x^(-(3/4:ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hxA) (sub_nonneg.mpr hbc))
          (DAMPED_POWER_ENVELOPE x A b hx hxA hb) (Real.rpow_nonneg hx0.le _)
          (mul_nonneg (sub_nonneg.mpr hbc) (Real.log_nonneg ha))
      _=_ := by unfold C; ring
  have hi : IntervalIntegrable (fun x : ℝ => x^(-(3/4:ℝ))) volume 1 (A:ℝ) :=
    (continuousOn_id.rpow_const (fun x hx => Or.inl (by
      rw [uIcc_of_le ha] at hx
      linarith [hx.1] : x≠0))).intervalIntegrable
  rw [←intervalIntegral.integral_sub
    (positive_interval_cpow_integrable A hA (point b t))
    (positive_interval_cpow_integrable A hA (point c t))]
  calc
    _≤∫ x in (1:ℝ)..(A:ℝ), C*x^(-(3/4:ℝ)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le ha _ (hi.const_mul C)
      exact Eventually.of_forall (fun x hx => hpt x hx.1.le hx.2)
    _=C*(4*((A:ℝ)^(1/4:ℝ)-1)) := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (r:= -(3/4:ℝ)) (Or.inl (by norm_num))]
      norm_num <;> ring
    _≤C*(4*(A:ℝ)^(1/4:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _=_ := by
      dsimp [C]
      rw [show (c-b)*Real.log (A:ℝ)*(A:ℝ)^(1/4-b:ℝ)*(4*(A:ℝ)^(1/4:ℝ)) =
        4*(c-b)*Real.log (A:ℝ)*((A:ℝ)^(1/4-b:ℝ)*(A:ℝ)^(1/4:ℝ)) by ring,
        powerEndpoint_product (A:ℝ) b ha0]
      ring

theorem CORRECTED_DRIFT_RETAINED_DAMPING
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : ℕ) (hA : 1≤A) (b c t : ℝ) (hb : b≤1/4) (hbc : b≤c) :
    ‖correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)‖ ≤
      4*(c-b)*((Real.log (A:ℝ))^2+Real.log (A:ℝ))*
        Real.sqrt (A:ℝ)*Real.exp (-b*Real.log (A:ℝ)) := by
  have hp := PRIME_DRIFT_RETAINED_DAMPING χ A hA b c t hb hbc
  have hi := PRINCIPAL_DRIFT_RETAINED_DAMPING A hA b c t hb hbc
  have hl := Real.log_nonneg (show (1:ℝ)≤A by exact_mod_cast hA)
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
      have hn : 0≤4*(c-b)*Real.log (A:ℝ)*Real.sqrt (A:ℝ)*Real.exp (-b*Real.log (A:ℝ)) := by positivity
      nlinarith only [hn])

#print axioms INVERSE_THREE_QUARTER_PREFIX
#print axioms DAMPED_POWER_ENVELOPE
#print axioms CORRECTED_DRIFT_RETAINED_DAMPING

end MasterPackage.IndependentRetainedDamping
