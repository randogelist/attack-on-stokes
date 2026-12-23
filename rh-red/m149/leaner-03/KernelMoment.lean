import Kernel
import Arch
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical

def poly (e o : ℝ) (k : ℕ) (r : ℝ) :=
  ∑ j ∈ Finset.range k, (e*r^(2*j+1) + o*r^(2*j+2))

theorem poly_id (e o : ℝ) (k : ℕ) (r : ℝ) :
    poly e o k r * (1-r^2) = (e+o*r) * (r - r^(2*k+1)) := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    unfold poly at *
    rw [Finset.sum_range_succ,add_mul,ih,
      show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add r (2*k+1) 2,
      pow_succ r (2*k+1)]
    ring

variable {q : ℕ} [NeZero q]
def arg (k : ℕ) := 2*(k:ℝ)+2

theorem poly_integral (q : ℕ) [NeZero q] (k : ℕ) :
    (∫ r in (0:ℝ)..1, poly (evens q) (odds q) k r) =
      arch q (arg k) - poles (arg k) - (arch q 2 - 3/2) := by
  induction k with
  | zero =>
    simp [arg,poly,poles]
    ring
  | succ k ih =>
    have hcont : Continuous (poly (evens q) (odds q) k) := by unfold poly; fun_prop
    have hu : Continuous (fun r : ℝ => evens q * r^(2*k+1)) := by fun_prop
    have hv : Continuous (fun r : ℝ => odds q * r^(2*k+2)) := by fun_prop
    have huv : Continuous (fun r : ℝ => evens q*r^(2*k+1) + odds q*r^(2*k+2)) := hu.add hv
    have hh := arch_difference (q := q) (s := arg k) (by unfold arg; positivity)
    rw [show arg (k+1) = arg k + 2 by simp [arg]; ring]
    have he (r : ℝ) : poly (evens q) (odds q) (k+1) r =
        poly (evens q) (odds q) k r + (evens q*r^(2*k+1) + odds q*r^(2*k+2)) := by
      simp only [poly,Finset.sum_range_succ]
    simp_rw [he]
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
        (huv.intervalIntegrable _ _),ih,
        intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_pow]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one]
    rw [show 2*(k:ℝ)+1+1 = arg k by unfold arg; ring, show 2*(k:ℝ)+2 = arg k from rfl]
    rw [← mul_div_assoc, ← mul_div_assoc (odds q),mul_one,mul_one]
    linarith only [hh]

theorem part_test {r : ℝ} (hr : 0 < r) (ht : r < 1) (e o : ℝ) (k : ℕ) :
    test (fun x => kernelRow e o x r) (2*k+1)
      (poly e o (k+1) r / (sN (2*k+1)*(sN (2*k+1)+1))) := by
  let n := 2*k+1
  have ha := (tent_test (a := 1) le_rfl n).scale r
  have hb := (tent_test (a := r⁻¹) (one_le_inv₀ hr |>.mpr ht.le) n).scale r⁻¹
  apply ((ha.sub hb).scale ((e+o*r)/(1-r^2))).change
  · intro x hx
    dsimp only [tent,kernelRow,part,kern]
    rw [one_mul,max_eq_left (sub_nonneg.mpr hx.2)]
    ring
  · have hn : 0 < 1-r^2 := by nlinarith
    have hm : r⁻¹ * (1/(r⁻¹)^(n+3)) = r^(2*(k+1)+1) := by
      rw [inv_pow,one_div,inv_inv, show n+3=2*(k+1)+1+1 by unfold n;omega,pow_succ]
      field_simp
    have he := poly_id e o (k+1) r
    rw [one_pow,← mul_div_assoc r⁻¹,hm,← mul_div_assoc r,← sub_div,
        div_one,mul_one,div_mul_div_comm, ← he]
    rw [show n = 2*k+1 from rfl]
    field_simp

theorem moment_swap {e o : ℝ} (he : 0 ≤ e) (ho : 0 ≤ o) (n : ℕ) :
    moment (row (D e o)) n =
      ∫ r in (0:ℝ)..1, moment (fun x => kernelRow e o x r) n := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let F (x r : ℝ) := x^n * kernelRow e o x r
  have hm : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry kernelRow part kern
    fun_prop
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (integrable_const (e+o)).mono' hm.aestronglyMeasurable ?_
    unfold μ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    obtain ⟨hx,hr⟩ := hz
    change ‖z.1^n * kernelRow e o z.1 z.2‖ ≤ e+o
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2)).trans
      (kernelRow_bound he ho ⟨hx.1.le,hx.2⟩ ⟨hr.1.le,hr.2⟩)
  simp only [moment,row_D,← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact integral_integral_swap (f := F) hi

theorem D_test (q : ℕ) [NeZero q] (k : ℕ) :
    let s := sN (2*k+1)
    test (row (D (evens q) (odds q))) (2*k+1)
      ((arch q s - poles s - (arch q 2 - 3/2))/(s*(s+1))) := by
  intro s
  have hx : s = arg (k+1) := by unfold s sN arg; push_cast; ring
  refine ⟨row_D_cont (evens_nonneg q) (odds_nonneg q),?_⟩
  rw [moment_swap (evens_nonneg q) (odds_nonneg q),hx,← poly_integral q (k+1),
     ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one ?_
  intro r hr
  rw [← hx]
  exact (part_test hr.1 hr.2 _ _ k).2

#print axioms D_test
end M149.Anchored
end
