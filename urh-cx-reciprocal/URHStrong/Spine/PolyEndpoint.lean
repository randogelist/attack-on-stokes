import URHStrong.Spine.Arithmetic

/-!
Evaluation at the left endpoint with weight x^10.
Multiplying coefficient i by (i-n)/(i+n+11) kills the top coefficient
and subtracts a nonnegative square from the integral. The resulting product
costs at most d^11 / 2048 from d = 4 onwards.
-/
set_option autoImplicit false
noncomputable section
namespace URHStrong.Weighted
open Finset MeasureTheory

def eval (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range d, a i * x^i

def mass (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^10 * (f x)^2

theorem mass_nonneg (f : ℝ → ℝ) : 0 ≤ mass f := by
  unfold mass
  apply intervalIntegral.integral_nonneg (show (0:ℝ) ≤ 1 by norm_num)
  intro x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _)

private def form (d : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range d, ∑ j ∈ range d, a i * a j / ((i:ℝ)+j+11)

private theorem monomial (i j : ℕ) (u v : ℝ) :
    (∫ x in (0:ℝ)..1, u*v*x^(i+j+10)) = u*v / ((i:ℝ)+j+11) := by
  have hp (n : ℕ) : (∫ x in (0:ℝ)..1, x^n) = 1 / ((n:ℝ)+1) := by
    rw [integral_pow]
    simp
  rw [intervalIntegral.integral_const_mul, hp]
  push_cast
  ring

private theorem form_eq (d : ℕ) (a : ℕ → ℝ) :
    mass (eval d a) = form d a := by
  let f (i j : ℕ) (x : ℝ) := a i * a j * x^(i+j+10)
  have he (x : ℝ) : x^10 * (eval d a x)^2 =
      ∑ i ∈ range d, ∑ j ∈ range d, f i j x := by
    unfold eval
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [pow_add, pow_add]
    ring
  unfold mass
  simp_rw [he]
  have hi (i j : ℕ) : Continuous (f i j) := by unfold f; fun_prop
  rw [intervalIntegral.integral_finsetSum (s := range d)
    (f := fun i x => ∑ j ∈ range d, f i j x)
    (fun i _ => (continuous_finsetSum (range d) (fun j _ => hi i j)).intervalIntegrable _ _)]
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (s := range d) (f := f i)
    (fun j _ => (hi i j).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl (fun j _ => monomial i j (a i) (a j))

private def lower (n : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  (((i:ℝ)-n) / ((i:ℝ)+n+11)) * a i

private theorem drop_last (n : ℕ) (a : ℕ → ℝ) :
    form (n+1) (lower n a) = form n (lower n a) := by
  have hz : lower n a n = 0 := by simp [lower]
  simp [form, Finset.sum_range_succ, hz]

private theorem entry (n i j : ℕ) (a : ℕ → ℝ) :
    a i * a j / ((i:ℝ)+j+11) -
      lower n a i * lower n a j / ((i:ℝ)+j+11) =
    (2*(n:ℝ)+11) *
      (a i / ((i:ℝ)+n+11) * (a j / ((j:ℝ)+n+11))) := by
  unfold lower
  have hi : 0 < (i:ℝ)+n+11 := by positivity
  have hj : 0 < (j:ℝ)+n+11 := by positivity
  have hij : 0 < (i:ℝ)+j+11 := by positivity
  field_simp
  <;> ring

private theorem contract (n : ℕ) (a : ℕ → ℝ) :
    mass (eval n (lower n a)) ≤ mass (eval (n+1) a) := by
  rw [form_eq, form_eq, ← drop_last]
  apply sub_nonneg.mp
  have e : form (n+1) a - form (n+1) (lower n a) =
      (2*(n:ℝ)+11) * (∑ i ∈ range (n+1), a i / ((i:ℝ)+n+11))^2 := by
    unfold form
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => entry n i j a)
  rw [e]
  positivity

private def factor : ℕ → ℝ
  | 0 => 0
  | 1 => 4
  | n+2 => (((n:ℝ)+1+11)/((n:ℝ)+1)) * factor (n+1)

private theorem factor_next (n : ℕ) (hn : 1 ≤ n) :
    factor (n+1) = ((n:ℝ)+11)/n * factor n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [factor, Nat.cast_succ]

private theorem factor_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ factor n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [factor]
  | succ k hk ih =>
    rw [factor_next k hk]
    positivity

private theorem factor_bound (d : ℕ) (hd : 4 ≤ d) :
    factor d ≤ (d:ℝ)^11 / 2048 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [factor]
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [factor_next n (by omega)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    calc
      _ ≤ ((n:ℝ)+11)/n * ((n:ℝ)^11 / 2048) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((n:ℝ)^11 + 11 * (n:ℝ)^10) / 2048 := by field_simp <;> ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (show (0:ℝ) ≤ 2048 by norm_num)
        have hb := pow_add_mul_le_add_pow hp.le (show 0 ≤ 2*(n:ℝ)+1 by positivity) 11
        norm_num at hb
        exact hb

private theorem first_bound (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℝ) :
    |a 0| ≤ factor d * Real.sqrt (mass (eval d a)) := by
  induction d, hd using Nat.le_induction generalizing a with
  | base =>
    have he : mass (eval 1 a) = (a 0)^2 / 11 := by
      rw [form_eq]
      simp [form, sq]
    rw [he, show factor 1 = 4 by norm_num [factor]]
    have hs := Real.sq_sqrt (show 0 ≤ (a 0)^2 / 11 by positivity)
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [sq_abs, mul_pow, hs]
    linarith only [sq_nonneg (a 0)]
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h0 : |a 0| = ((n:ℝ)+11)/n * |lower n a 0| := by
      simp only [lower, Nat.cast_zero, zero_sub, zero_add, abs_mul, abs_div, abs_neg,
        abs_of_pos hp, abs_of_pos (show 0 < (n:ℝ)+11 by positivity)]
      field_simp <;> ring
    rw [factor_next n hn, h0, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ih (lower n a)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (contract n a)) (factor_nonneg n hn)))
      (by positivity)

/-- Endpoint inequality for the weighted interval. -/
theorem endpoint (d : ℕ) (hd : 4 ≤ d) (a : ℕ → ℝ) :
    |eval d a 0| ≤ ((d:ℝ)^11 / 2048) * Real.sqrt (mass (eval d a)) := by
  have he : eval d a 0 = a 0 := by
    unfold eval
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < d))]
    · simp
    · intro i _ hi
      rw [zero_pow hi, mul_zero]
  rw [he]
  exact (first_bound d (by omega) a).trans
    (mul_le_mul_of_nonneg_right (factor_bound d hd) (Real.sqrt_nonneg _))

end URHStrong.Weighted
end
