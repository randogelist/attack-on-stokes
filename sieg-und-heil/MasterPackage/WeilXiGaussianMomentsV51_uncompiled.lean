import MasterPackage.WeilXiThetaPolynomialV50_uncompiled
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit false
noncomputable section

open Complex Real Set MeasureTheory
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilXiGaussianMomentsV51

open WeilXiThetaSplitV50
open WeilXiThetaPolynomialV50

/-! UNCOMPILED. Literal finite Gaussian sums for the theta moments.
The native Jacobi theta expansion gives the actual normalization.
The uniform omitted Gaussian mass is exponentially small in N^2.
No numerical evaluator or zero enumeration is assumed. -/

def gaussianTerm (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-Real.pi*((n : ℝ)+1)^2*t)

def gaussianSum (t : ℝ) : ℝ := ∑' n : ℕ, gaussianTerm t n

def finiteGaussian (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, gaussianTerm t n

theorem gaussianTerm_nonneg (t : ℝ) (n : ℕ) : 0 ≤ gaussianTerm t n :=
  Real.exp_nonneg _

theorem gaussianTerm_cast (t : ℝ) (n : ℕ) :
    (gaussianTerm t n : ℂ) =
      Complex.exp ((Real.pi : ℂ)*Complex.I*((n : ℂ)+1)^2*
        (Complex.I*(t : ℂ))) := by
  unfold gaussianTerm
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    _ = ((Real.pi : ℂ)*((n : ℂ)+1)^2*(t : ℂ))*Complex.I^2 := by
      rw [Complex.I_sq]
      ring
    _ = _ := by ring

theorem gaussian_summable (t : ℝ) (ht : 0<t) :
    Summable (gaussianTerm t) := by
  have h := (hasSum_nat_jacobiTheta
    (τ := Complex.I*(t : ℂ)) (by simpa using ht)).summable
  apply Complex.summable_ofReal.mp
  exact h.congr (fun n => (gaussianTerm_cast t n).symm)

theorem THETA_REMAINDER_EQ_GAUSSIAN (t : ℝ) (ht : 0<t) :
    thetaRemainder t = 2*(gaussianSum t : ℂ) := by
  unfold thetaRemainder gaussianSum
  rw [jacobiTheta_eq_tsum_nat (τ := Complex.I*(t : ℂ)) (by simpa using ht)]
  simp_rw [← gaussianTerm_cast t, ← Complex.ofReal_tsum]
  ring

theorem THETA_PREFACTOR_EQ_GAUSSIAN (t : ℝ) (ht : 0<t) :
    thetaPrefactor t = (gaussianSum t/t : ℝ) := by
  unfold thetaPrefactor
  rw [THETA_REMAINDER_EQ_GAUSSIAN t ht]
  push_cast
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [hn] <;> ring

def gaussianTailRadius (N : ℕ) : ℝ := 2*Real.exp (-((N : ℝ)+1)^2)

theorem gaussian_tail_term_le (N n : ℕ) (t : ℝ) (ht : 1≤t) :
    gaussianTerm t (n+N) ≤
      Real.exp (-((N : ℝ)+1)^2)*(1/2 : ℝ)^n := by
  have hp : (1 : ℝ)≤Real.pi := by linarith [Real.pi_gt_three]
  have hn : 0≤(n : ℝ) := by positivity
  have hN : 0≤(N : ℝ) := by positivity
  let a : ℝ := ((n+N : ℕ) : ℝ)+1
  have hsq : ((N : ℝ)+1)^2+(n : ℝ)≤a^2 := by
    dsimp [a]
    push_cast
    nlinarith only [hn,hN,sq_nonneg (n : ℝ),
      mul_nonneg hn hN]
  have ha : a^2≤Real.pi*a^2*t := by
    calc
      a^2 = a^2*1 := by ring
      _ ≤ (Real.pi*a^2)*t := mul_le_mul
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (sq_nonneg a))
        ht zero_le_one (by positivity)
  have he : gaussianTerm t (n+N) ≤
      Real.exp (-((N : ℝ)+1)^2-(n : ℝ)) := by
    unfold gaussianTerm
    apply Real.exp_le_exp.mpr
    change -Real.pi*a^2*t≤-((N : ℝ)+1)^2-(n : ℝ)
    linarith only [hsq,ha]
  have hhalf : Real.exp (-1)≤(1/2 : ℝ) := by
    rw [Real.exp_neg,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hpow : Real.exp (-(n : ℝ)) ≤ (1/2 : ℝ)^n := by
    rw [show -(n : ℝ)=(n : ℝ)*(-1) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hhalf n
  exact he.trans (by
    rw [sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))

/-- The nonnegative omitted Gaussian sum is bounded on all t>=1,
without a theta-derivative approximation. -/
theorem GAUSSIAN_FINITE_TAIL (N : ℕ) (t : ℝ) (ht : 1≤t) :
    0≤gaussianSum t-finiteGaussian N t ∧
      gaussianSum t-finiteGaussian N t≤gaussianTailRadius N := by
  have hS := gaussian_summable t (zero_lt_one.trans_le ht)
  have hShift : Summable (fun n : ℕ => gaussianTerm t (n+N)) :=
    (summable_nat_add_iff N).2 hS
  have hMaj := summable_geometric_two.mul_left
    (Real.exp (-((N : ℝ)+1)^2))
  have hSplit : finiteGaussian N t+(∑' n : ℕ, gaussianTerm t (n+N)) =
      gaussianSum t := hS.sum_add_tsum_nat_add N
  have hEq : gaussianSum t-finiteGaussian N t =
      ∑' n : ℕ, gaussianTerm t (n+N) := by linarith only [hSplit]
  rw [hEq]
  constructor
  · exact tsum_nonneg (fun _ => gaussianTerm_nonneg _ _)
  · calc
      _ ≤ ∑' n : ℕ, Real.exp (-((N : ℝ)+1)^2)*(1/2 : ℝ)^n :=
        hShift.tsum_le_tsum (fun n => gaussian_tail_term_le N n t ht) hMaj
      _ = _ := by
        rw [tsum_mul_left,tsum_geometric_two]
        unfold gaussianTailRadius
        ring

def finitePrefactor (N : ℕ) (t : ℝ) : ℝ := finiteGaussian N t/t

def momentWeight (k : ℕ) (t : ℝ) : ℝ :=
  (Real.log t/2)^k/(k.factorial : ℝ)

def finiteMomentDensity (N k : ℕ) (t : ℝ) : ℝ :=
  finitePrefactor N t*momentWeight k t

def finiteMoment (T : ℝ) (N k : ℕ) : ℝ :=
  ∫ t in (1 : ℝ)..T, finiteMomentDensity N k t

theorem finitePrefactor_nonneg (N : ℕ) (t : ℝ) (ht : 1≤t) :
    0≤finitePrefactor N t := by
  unfold finitePrefactor finiteGaussian
  exact div_nonneg (Finset.sum_nonneg (fun n _ => gaussianTerm_nonneg t n))
    (zero_le_one.trans ht)

theorem finitePrefactor_antitone (N : ℕ) :
    AntitoneOn (finitePrefactor N) (Set.Ici (1 : ℝ)) := by
  intro t ht u hu htu
  have ht0 : 0<t := zero_lt_one.trans_le ht
  have hsum : finiteGaussian N u≤finiteGaussian N t := by
    unfold finiteGaussian
    apply Finset.sum_le_sum
    intro n hn
    unfold gaussianTerm
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left htu (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
  have hG : 0≤finiteGaussian N t :=
    Finset.sum_nonneg (fun n _ => gaussianTerm_nonneg t n)
  unfold finitePrefactor
  exact (div_le_div_of_nonneg_right hsum (zero_le_one.trans hu)).trans
    (div_le_div_of_nonneg_left hG ht0 htu)

theorem momentWeight_nonneg (k : ℕ) (t : ℝ) (ht : 1≤t) :
    0≤momentWeight k t := by
  unfold momentWeight
  have hl := Real.log_nonneg ht
  positivity

theorem momentWeight_monotone (k : ℕ) :
    MonotoneOn (momentWeight k) (Set.Ici (1 : ℝ)) := by
  intro t ht u hu htu
  have hl := Real.log_le_log (zero_lt_one.trans_le ht) htu
  unfold momentWeight
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (show 0≤Real.log t/2 by linarith [Real.log_nonneg ht])
      (show Real.log t/2≤Real.log u/2 by linarith only [hl]) k)
    (by positivity)

theorem finiteMomentDensity_continuousOn (N k : ℕ) :
    ContinuousOn (finiteMomentDensity N k) (Set.Ici (1 : ℝ)) := by
  intro t ht
  have ht0 : 0<t := zero_lt_one.trans_le ht
  have hlog := Real.continuousAt_log ht0.ne'
  unfold finiteMomentDensity finitePrefactor finiteGaussian gaussianTerm momentWeight
  apply ContinuousAt.continuousWithinAt
  fun_prop

theorem momentDensity_eq_gaussian (k : ℕ) (t : ℝ) (ht : 0<t) :
    momentDensity k t = ((gaussianSum t/t)*momentWeight k t : ℝ) := by
  unfold momentDensity momentWeight
  rw [THETA_PREFACTOR_EQ_GAUSSIAN t ht]
  push_cast <;> rfl

theorem FINITE_MOMENT_POINTWISE_ERROR
    (N k : ℕ) (T t : ℝ) (ht : t∈Set.Icc (1 : ℝ) T) :
    ‖momentDensity k t-(finiteMomentDensity N k t : ℂ)‖≤
      gaussianTailRadius N*momentWeight k T := by
  have ht0 : 0<t := zero_lt_one.trans_le ht.1
  have htail := GAUSSIAN_FINITE_TAIL N t ht.1
  have hw := momentWeight_nonneg k t ht.1
  have hwT := momentWeight_monotone k ht.1 (ht.1.trans ht.2) ht.2
  rw [momentDensity_eq_gaussian k t ht0]
  unfold finiteMomentDensity finitePrefactor
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [show gaussianSum t/t*momentWeight k t-
      finiteGaussian N t/t*momentWeight k t =
      ((gaussianSum t-finiteGaussian N t)/t)*momentWeight k t by ring]
  have hd := div_nonneg htail.1 ht0.le
  rw [abs_of_nonneg (mul_nonneg hd hw)]
  have he : (gaussianSum t-finiteGaussian N t)/t≤gaussianTailRadius N := by
    calc
      _ ≤ gaussianSum t-finiteGaussian N t :=
        (div_le_iff₀ ht0).2 (by
          have h := mul_le_mul_of_nonneg_right ht.1 htail.1
          linarith only [h])
      _ ≤ _ := htail.2
  exact mul_le_mul he hwT hw ((div_nonneg htail.1 ht0.le).trans he)

def finiteMomentTailRadius (T : ℝ) (N k : ℕ) : ℝ :=
  (T-1)*gaussianTailRadius N*momentWeight k T

theorem FINITE_GAUSSIAN_MOMENT_ERROR
    (T : ℝ) (hT : 1≤T) (N k : ℕ) :
    ‖thetaMoment T k-(finiteMoment T N k : ℂ)‖≤
      finiteMomentTailRadius T N k := by
  have hF : IntervalIntegrable (fun t => (finiteMomentDensity N k t : ℂ)) volume 1 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact Complex.continuous_ofReal.comp_continuousOn
      ((finiteMomentDensity_continuousOn N k).mono (fun _ ht => ht.1))
  have hM : IntervalIntegrable (momentDensity k) volume 1 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    intro t ht
    exact (momentDensity_continuousAt k t
      (zero_lt_one.trans_le ht.1)).continuousWithinAt
  unfold thetaMoment finiteMoment
  rw [← intervalIntegral.integral_ofReal,← intervalIntegral.integral_sub hM hF]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 : ℝ)) (b := T) (C := gaussianTailRadius N*momentWeight k T)
    (f := fun t => momentDensity k t-(finiteMomentDensity N k t : ℂ))
    (fun t ht => by
      have hh : t∈Set.Ioc (1 : ℝ) T := by
        simpa only [Set.uIoc_of_le hT] using ht
      exact FINITE_MOMENT_POINTWISE_ERROR N k T t (Set.Ioc_subset_Icc_self hh))
  rw [abs_of_nonneg (sub_nonneg.mpr hT)] at h
  unfold finiteMomentTailRadius
  exact h.trans_eq (by ring)

end MasterPackage.WeilXiGaussianMomentsV51
