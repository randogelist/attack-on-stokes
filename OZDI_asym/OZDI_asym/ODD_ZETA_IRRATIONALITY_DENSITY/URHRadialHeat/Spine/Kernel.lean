import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive radial heat kernel in dimension four

The series in (101.2) defines the kernel. A term of the exponential series at
x = √t √y bounds one factor of the Bessel series, leaving a summable majorant.
This computation does not need the integral representation on the sphere.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

def kernelTerm (t y : ℝ) (q : ℕ) : ℝ :=
  (t * y) ^ q / ((q.factorial : ℝ) * ((q + 1).factorial : ℝ))

def kernel (t y : ℝ) : ℝ :=
  t * Real.exp (-t - y) * ∑' q : ℕ, kernelTerm t y q

variable {t y : ℝ}

theorem kernelTerm_nonneg (ht : 0 ≤ t) (hy : 0 ≤ y) (q : ℕ) :
    0 ≤ kernelTerm t y q := by
  unfold kernelTerm
  positivity

private theorem term_majorant (ht : 0 ≤ t) (hy : 0 ≤ y) (q : ℕ) :
    kernelTerm t y q ≤
      Real.exp (Real.sqrt t * Real.sqrt y) *
        ((Real.sqrt t * Real.sqrt y) ^ q / (q.factorial : ℝ)) := by
  let x := Real.sqrt t * Real.sqrt y
  have hx : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : x ^ 2 = t * y := by
    unfold x
    rw [mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hy]
  have hfac : (q.factorial : ℝ) ≤ ((q + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ q))
  have hpos : 0 < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  calc
    kernelTerm t y q =
        (x ^ q / ((q + 1).factorial : ℝ)) * (x ^ q / (q.factorial : ℝ)) := by
      unfold kernelTerm
      rw [div_mul_div_comm, ← mul_pow, ← sq, hsq,
        mul_comm (((q + 1).factorial : ℝ)) (q.factorial : ℝ)]
    _ ≤ Real.exp x * (x ^ q / (q.factorial : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg hx q) hpos.le)
      exact (div_le_div_of_nonneg_left (pow_nonneg hx _) hpos hfac).trans
        (Real.pow_div_factorial_le_exp x hx q)

private theorem majorant_sum (x : ℝ) :
    HasSum (fun q : ℕ => Real.exp x * (x ^ q / (q.factorial : ℝ)))
      (Real.exp x * Real.exp x) := by
  have h : HasSum (fun q : ℕ => x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact h.mul_left (Real.exp x)

theorem kernel_summable (ht : 0 ≤ t) (hy : 0 ≤ y) :
    Summable (kernelTerm t y) :=
  (majorant_sum (Real.sqrt t * Real.sqrt y)).summable.of_nonneg_of_le
    (kernelTerm_nonneg ht hy) (term_majorant ht hy)

theorem kernel_nonneg (ht : 0 ≤ t) (hy : 0 ≤ y) : 0 ≤ kernel t y :=
  mul_nonneg (mul_nonneg ht (Real.exp_pos _).le) (tsum_nonneg (kernelTerm_nonneg ht hy))

theorem kernel_pos (ht : 0 < t) (hy : 0 ≤ y) : 0 < kernel t y := by
  have h := (kernel_summable ht.le hy).le_tsum 0
    (fun q _ => kernelTerm_nonneg ht.le hy q)
  have h0 : 0 < kernelTerm t y 0 := by norm_num [kernelTerm, Nat.factorial]
  exact mul_pos (mul_pos ht (Real.exp_pos _)) (lt_of_lt_of_le h0 h)

theorem kernel_le (ht : 0 ≤ t) (hy : 0 ≤ y) :
    kernel t y ≤ t * Real.exp (-(Real.sqrt t - Real.sqrt y)^2) := by
  let x := Real.sqrt t * Real.sqrt y
  have hb : (∑' q : ℕ, kernelTerm t y q) ≤ Real.exp x * Real.exp x :=
    hasSum_le (term_majorant ht hy) (kernel_summable ht hy).hasSum (majorant_sum x)
  have he : -t - y + (x + x) = -(Real.sqrt t - Real.sqrt y)^2 := by
    unfold x
    rw [sub_sq, Real.sq_sqrt ht, Real.sq_sqrt hy]
    ring
  calc
    kernel t y ≤ t * Real.exp (-t - y) * (Real.exp x * Real.exp x) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg ht (Real.exp_pos _).le)
    _ = t * Real.exp (-(Real.sqrt t - Real.sqrt y)^2) := by
      rw [← Real.exp_add, mul_assoc, ← Real.exp_add, he]

/-- Gaussian decay past the cutoff in (101.3), including equality at the boundary. -/
theorem kernel_le_tail (ht : 0 ≤ t) (h : 16 * t ≤ y) :
    kernel t y ≤ t * Real.exp (-(9 * y / 16)) := by
  have hy : 0 ≤ y := le_trans (by positivity) h
  have hs : 4 * Real.sqrt t ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt ht]
    norm_num
    exact h
  have hd : 3 * Real.sqrt y / 4 ≤ Real.sqrt y - Real.sqrt t := by linarith only [hs]
  have hsq := pow_le_pow_left₀ (by positivity) hd 2
  refine (kernel_le ht hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht)
  rw [div_pow, mul_pow, Real.sq_sqrt hy] at hsq
  rw [← neg_sub (Real.sqrt y) (Real.sqrt t), neg_sq]
  linarith only [hsq]

end Secondgen.Admission.OddURH.RadialHeat

#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_summable
#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_pos
#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_le
#print axioms Secondgen.Admission.OddURH.RadialHeat.kernel_le_tail

end
