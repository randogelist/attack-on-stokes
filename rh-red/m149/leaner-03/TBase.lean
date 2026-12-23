import EvenBase
import Wave
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set

abbrev unitI := Icc (0 : ℝ) 1
def test (f : ℝ → ℝ) (n : ℕ) (v : ℝ) : Prop :=
  ContinuousOn f unitI ∧ moment f n = v

variable {f g : ℝ → ℝ} {a b : ℝ} {n : ℕ}

theorem test.change (h : test f n a) (e : ∀ x ∈ unitI, g x = f x) (v : a = b) :
    test g n b := by
  refine ⟨h.1.congr e, ?_⟩
  rw [← v, ← h.2]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro x hx
  simp only [e x hx]

theorem test.int (h : test f n a) :
    IntervalIntegrable (fun x => x^n * f x) volume 0 1 :=
  ((continuous_id.pow n).continuousOn.mul h.1).intervalIntegrable_of_Icc zero_le_one

theorem test.add (h : test f n a) (k : test g n b) :
    test (fun x => f x + g x) n (a+b) := by
  refine ⟨h.1.add k.1, ?_⟩
  rw [← h.2, ← k.2]
  simp only [moment, mul_add, intervalIntegral.integral_add h.int k.int]

theorem test.sub (h : test f n a) (k : test g n b) :
    test (fun x => f x - g x) n (a-b) := by
  refine ⟨h.1.sub k.1, ?_⟩
  rw [← h.2, ← k.2]
  simp only [moment, mul_sub, intervalIntegral.integral_sub h.int k.int]

theorem test.scale (h : test f n a) (c : ℝ) :
    test (fun x => c * f x) n (c*a) := by
  refine ⟨continuousOn_const.mul h.1, ?_⟩
  rw [← h.2]
  simp only [moment, mul_left_comm _ c, intervalIntegral.integral_const_mul]

theorem test.fin {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i, test (F i) n (v i)) :
    test (fun x => ∑ i, F i x) n (∑ i, v i) := by
  refine ⟨continuousOn_finsetSum _ (fun i _ => (h i).1), ?_⟩
  simp only [moment, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).int)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

theorem test.series {ι : Type} [Countable ι] {F : ι → ℝ → ℝ} {v w : ι → ℝ}
    (h : ∀ i, test (F i) n (v i)) (hw : Summable w)
    (bound : ∀ i x, x ∈ unitI → ‖F i x‖ ≤ w i) (hs : HasSum v a) :
    test (fun x => ∑' i, F i x) n a := by
  refine ⟨continuousOn_tsum (fun i => (h i).1) hw bound, ?_⟩
  have H : HasSum (fun i => moment (F i) n) (moment (fun x => ∑' i, F i x) n) := by
    let T (i : ι) (x : ℝ) := x^n * F i x
    simp only [moment, intervalIntegral.integral_of_le zero_le_one]
    refine hasSum_integral_of_dominated_convergence (F := T) (fun i _ => w i)
      (fun i => ((continuous_id.pow n).continuousOn.mul (h i).1).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      ?_ (Filter.Eventually.of_forall fun _ => hw) (integrable_const _) ?_
    · intro i
      filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)] with x hx
      unfold T
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2)).trans
        (bound _ _ ⟨hx.1.le,hx.2⟩)
    · filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)] with x hx
      have ht : Summable (fun i => F i x) :=
        Summable.of_norm_bounded hw (fun i => bound i x ⟨hx.1.le,hx.2⟩)
      exact ht.hasSum.mul_left (x ^ n)
  exact H.unique (hs.congr_fun (fun i => (h i).2))

def row (F : ℝ → ℝ) (x : ℝ) := x^3 * F x⁻¹

theorem test.sqrt (h : test f (2*n+1) a) :
    test (fun t => f (√t)) n (2*a) := by
  refine ⟨h.1.comp Real.continuous_sqrt.continuousOn (fun t ht =>
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one⟩), ?_⟩
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun t : ℝ => t^2) (f' := fun t => 2*t)
    (g := fun t => t^n * f (√t))
    (by fun_prop) (fun t _ => by simpa using (hasDerivAt_pow 2 t))
    (by simp only [min_eq_left zero_le_one]; exact fun t ht => mul_nonneg (by norm_num) ht.1.le)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), one_pow, Function.comp_apply] at he
  rw [← h.2, moment, ← he, moment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  dsimp only
  rw [Real.sqrt_sq ht.1, pow_succ t (2*n), pow_mul]
  ring

theorem test.pow (n j : ℕ) : test (fun x => x^j) n (1 / ((n:ℝ)+j+1)) := by
  refine ⟨by fun_prop, ?_⟩
  simp only [moment, ← pow_add, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, Nat.cast_add]

theorem logMoment (k : ℕ) : (∫ x in (0:ℝ)..1, x^k * Real.log x) = -1/((k:ℝ)+1)^2 := by
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun x : ℝ => x^(k+1))
    (f' := fun x => ((k:ℝ)+1)*x^k) (g := Real.log)
    (by fun_prop) (fun x _ => by simpa using hasDerivAt_pow (k+1) x)
    (by simp only [min_eq_left zero_le_one]; intro t ht; exact mul_nonneg (by positivity) (pow_nonneg ht.1.le k))
  simp only [zero_pow (Nat.succ_ne_zero _),one_pow, integral_log, Real.log_one, zero_mul,
    mul_zero, sub_zero, zero_sub, add_zero, Function.comp_apply, Real.log_pow, Nat.cast_succ] at he
  have eq : ((k:ℝ)+1)^2 * (∫ x in (0:ℝ)..1, x^k * Real.log x) = -1 := by
    rw [← intervalIntegral.integral_const_mul, ← he]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  exact (eq_div_iff (by positivity : ((k:ℝ)+1)^2 ≠ 0)).mpr (by rwa [mul_comm])

theorem test.log (n : ℕ) : test (fun x => x^2 * Real.log x) n (-1/((n:ℝ)+3)^2) := by
  have cont : Continuous (fun x : ℝ => x^2 * Real.log x) := by
    simp_rw [sq, mul_assoc]
    exact continuous_id.mul Real.continuous_mul_log
  refine ⟨cont.continuousOn, ?_⟩
  simp only [moment, ← mul_assoc, ← pow_add, logMoment, Nat.cast_add, Nat.cast_ofNat]
  ring
end M149.Anchored
end
