import MasterPackage.WeilXiThetaSplitV50_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section

open Complex Real Set MeasureTheory
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilXiThetaEnvelopeV50

open WeilContourCountV44
open WeilXiThetaSplitV50

/-! UNCOMPILED. Explicit envelope for the native theta half-integral.
The exponential integration tail depends on a bound for the real
parts of s and 1-s, not on their imaginary parts. The integer B is
deliberately conservative; no zero hypothesis is required. -/

theorem THETA_REMAINDER_DECAY (t : ℝ) (ht : 1≤t) :
    ‖thetaRemainder t‖ ≤ 4*Real.exp (-t) := by
  let q := Real.exp (-Real.pi*t)
  have ht0 : 0<t := by linarith
  have hp : (1 : ℝ)≤Real.pi := by linarith [Real.pi_gt_three]
  have hqt : q≤Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hp ht0.le
    linarith only [h]
  have he : 2≤Real.exp t := by linarith [Real.add_one_le_exp t]
  have hhalf : Real.exp (-t)≤1/2 := by
    rw [Real.exp_neg,← one_div]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he)
  have hq : q≤1/2 := hqt.trans hhalf
  have hq0 : 0≤q := Real.exp_nonneg _
  have hd : 0<1-q := by linarith
  have hcoef : 2/(1-q)≤4 := (div_le_iff₀ hd).mpr (by linarith)
  have h := norm_jacobiTheta_sub_one_le
    (τ := Complex.I*(t : ℂ)) (by simpa using ht0)
  have h' : ‖thetaRemainder t‖≤2/(1-q)*q := by
    simpa [thetaRemainder,q] using h
  exact h'.trans ((mul_le_mul_of_nonneg_right hcoef hq0).trans
    (mul_le_mul_of_nonneg_left hqt (by norm_num)))

theorem THETA_PREFACTOR_DECAY (t : ℝ) (ht : 1≤t) :
    ‖thetaPrefactor t‖≤2*Real.exp (-t) := by
  have ht0 : 0<t := by linarith
  have hden : ‖(2 : ℂ)*(t : ℂ)‖=2*t := by
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
  unfold thetaPrefactor
  rw [norm_div,hden]
  calc
    _ ≤ (4*Real.exp (-t))/(2*t) :=
      div_le_div_of_nonneg_right (THETA_REMAINDER_DECAY t ht) (by positivity)
    _ ≤ _ := by
      apply (div_le_iff₀ (show 0<2*t by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right ht (Real.exp_nonneg (-t))
      nlinarith only [h]

theorem THETA_PREFACTOR_LE_TWO (t : ℝ) (ht : 1≤t) :
    ‖thetaPrefactor t‖≤2 := by
  have he : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (THETA_PREFACTOR_DECAY t ht).trans (by linarith)

theorem thetaExp_norm_le_pow (s : ℂ) (B : ℕ) (t : ℝ)
    (ht : 1≤t) (hs : s.re≤2*(B : ℝ)) :
    ‖thetaExp s t‖≤t^B := by
  have ht0 : 0<t := by linarith
  have hl : 0≤Real.log t := Real.log_nonneg ht
  unfold thetaExp
  rw [Complex.norm_exp,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  calc
    Real.exp (s.re*(Real.log t/2)) ≤ Real.exp ((B : ℝ)*Real.log t) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hs hl
      linarith only [h]
    _ = _ := by rw [Real.exp_nat_mul,Real.exp_log ht0]

def thetaMassConstant (B : ℕ) : ℝ :=
  4*(2 : ℝ)^B*(B.factorial : ℝ)

theorem thetaMassConstant_nonneg (B : ℕ) : 0≤thetaMassConstant B := by
  unfold thetaMassConstant
  positivity

theorem pow_mul_exp_neg_le (B : ℕ) (t : ℝ) (ht : 0≤t) :
    t^B*Real.exp (-t)≤(2 : ℝ)^B*(B.factorial : ℝ)*Real.exp (-t/2) := by
  have hf : 0<(B.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos B
  have h := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (show 0≤t/2 by linarith) B)
  have hp : t^B≤(2 : ℝ)^B*(B.factorial : ℝ)*Real.exp (t/2) := by
    have hh := mul_le_mul_of_nonneg_left h
      (show 0≤(2 : ℝ)^B by positivity)
    calc
      t^B = (2 : ℝ)^B*(t/2)^B := by
        rw [← mul_pow]
        congr 1
        ring
      _ ≤ _ := by simpa [mul_assoc,mul_left_comm,mul_comm] using hh
  calc
    _ ≤ ((2 : ℝ)^B*(B.factorial : ℝ)*Real.exp (t/2))*Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 1
      congr 1
      ring

theorem THETA_INTEGRAND_EXPONENTIAL_ENVELOPE
    (s : ℂ) (B : ℕ) (t : ℝ) (ht : 1≤t)
    (hs : s.re≤2*(B : ℝ)) (hRef : (1-s).re≤2*(B : ℝ)) :
    ‖thetaIntegrand s t‖≤thetaMassConstant B*Real.exp (-t/2) := by
  have ht0 : 0≤t := by linarith
  have hsum : ‖thetaExp s t+thetaExp (1-s) t‖≤2*t^B := by
    exact (norm_add_le _ _).trans (by
      have h₁ := thetaExp_norm_le_pow s B t ht hs
      have h₂ := thetaExp_norm_le_pow (1-s) B t ht hRef
      linarith only [h₁,h₂])
  unfold thetaIntegrand
  rw [norm_mul]
  calc
    _ ≤ (2*Real.exp (-t))*(2*t^B) :=
      mul_le_mul (THETA_PREFACTOR_DECAY t ht) hsum (norm_nonneg _) (by positivity)
    _ = 4*(t^B*Real.exp (-t)) := by ring
    _ ≤ _ := by
      unfold thetaMassConstant
      have h := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le B t ht0)
        (show (0 : ℝ)≤4 by norm_num)
      simpa only [mul_assoc] using h

/-- Explicit integration tail, derived from the literal theta envelope. -/
theorem THETA_INTEGRAL_TAIL_BOUND
    (s : ℂ) (B : ℕ) (T : ℝ) (hT : 1≤T)
    (hs : s.re≤2*(B : ℝ)) (hRef : (1-s).re≤2*(B : ℝ)) :
    ‖∫ t in Set.Ioi T, thetaIntegrand s t‖≤
      2*thetaMassConstant B*Real.exp (-T/2) := by
  have hInt : IntegrableOn (thetaIntegrand s) (Set.Ioi T) :=
    (thetaIntegrand_integrable s).mono_set (Set.Ioi_subset_Ioi hT)
  have hMaj : IntegrableOn (fun t : ℝ =>
      thetaMassConstant B*Real.exp (-t/2)) (Set.Ioi T) := by
    have h := (integrableOn_exp_mul_Ioi (a := (-1/2 : ℝ)) (by norm_num) T).const_mul
      (thetaMassConstant B)
    convert h using 1
    funext t
    congr 2
    ring
  calc
    _ ≤ ∫ t in Set.Ioi T, ‖thetaIntegrand s t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi T, thetaMassConstant B*Real.exp (-t/2) :=
      setIntegral_mono_on hInt.norm hMaj measurableSet_Ioi
        (fun t ht => THETA_INTEGRAND_EXPONENTIAL_ENVELOPE s B t
          (hT.trans ht.le) hs hRef)
    _ = _ := by
      rw [integral_const_mul]
      have he : (fun t : ℝ => Real.exp (-t/2)) =
          fun t : ℝ => Real.exp ((-1/2 : ℝ)*t) := by
        funext t
        congr 1
        ring
      rw [he,integral_exp_mul_Ioi (by norm_num : (-1/2 : ℝ)<0)]
      have hh : (-1/2 : ℝ)*T = -T/2 := by ring
      rw [hh]
      ring

/-- A uniform entire Xi envelope for the V49 disk receiver. -/
theorem XI_NORM_BOUND_FROM_THETA
    (s : ℂ) (B : ℕ) (R : ℝ)
    (hR : 0≤R) (hs : ‖s‖≤R) (hRef : ‖1-s‖≤R)
    (hRe : s.re≤2*(B : ℝ)) (hReRef : (1-s).re≤2*(B : ℝ)) :
    ‖principalXi s‖≤1/2+R^2*thetaMassConstant B := by
  have hcoef : ‖s*(s-1)/2‖≤R^2/2 := by
    rw [norm_div,norm_mul,show s-1 = -(1-s) by ring,norm_neg]
    simpa only [Complex.norm_two,pow_two] using
      div_le_div_of_nonneg_right
        (mul_le_mul hs hRef (norm_nonneg _) hR) (by norm_num : (0 : ℝ)≤2)
  have hTail := THETA_INTEGRAL_TAIL_BOUND s B 1 le_rfl hRe hReRef
  have hTail' : ‖∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t‖≤
      2*thetaMassConstant B := by
    exact hTail.trans (by
      have h := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by norm_num : -(1 : ℝ)/2≤0))
        (mul_nonneg (by norm_num) (thetaMassConstant_nonneg B))
      simpa using h)
  rw [PRINCIPAL_XI_THETA_INTEGRAL]
  calc
    _ ≤ ‖(1/2 : ℂ)‖+
        ‖(s*(s-1)/2)*(∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t)‖ :=
      norm_add_le _ _
    _ ≤ 1/2+(R^2/2)*(2*thetaMassConstant B) := by
      rw [norm_mul]
      have hHalf : ‖(1/2 : ℂ)‖=(1/2 : ℝ) := by norm_num
      rw [hHalf]
      exact add_le_add_left (mul_le_mul hcoef hTail' (norm_nonneg _) (by positivity)) _
    _ = _ := by ring

end MasterPackage.WeilXiThetaEnvelopeV50
