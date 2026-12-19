import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandTail
import Mathlib.Analysis.Complex.AbsMax

/-!
# Count the finite Euler roots by the maximum modulus principle

For a root a in the disk of radius 2^n about zero, reflect its linear
factor across a larger circle about 5/2. This preserves the modulus on
the circle and improves the modulus at the center by a factor of at
least two. The argument counts each occurrence of a separately.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped ComplexConjugate

/-- Twice a radius that covers the disk of interest after translation. -/
def circleRadius (n : ℕ) : ℝ := 2 * (2^n + 5/2)

theorem circleRadius_pos (n : ℕ) : 0 < circleRadius n := by
  unfold circleRadius
  positivity

namespace Counting

private def linear (n : ℕ) (a z : ℂ) : ℂ :=
  if ‖a‖ ≤ (2 : ℝ)^n then
    ((circleRadius n : ℂ)^2 - (z - 5/2) * conj (a - 5/2)) / (circleRadius n : ℂ)
  else z - a

private theorem linear_diff (n : ℕ) (a : ℂ) : Differentiable ℂ (linear n a) := by
  unfold linear
  by_cases ha : ‖a‖ ≤ (2 : ℝ)^n
  · simp only [if_pos ha]
    fun_prop
  · simp only [if_neg ha]
    fun_prop

private theorem linear_sphere (n : ℕ) (a z : ℂ) (hz : z ∈ sphere (5/2 : ℂ) (circleRadius n)) :
    ‖linear n a z‖ = ‖z - a‖ := by
  by_cases ha : ‖a‖ ≤ (2 : ℝ)^n
  · have hr := circleRadius_pos n
    have hz' : ‖z - 5/2‖ = circleRadius n := mem_sphere_iff_norm.mp hz
    have he : (circleRadius n : ℂ)^2 = (z - 5/2) * conj (z - 5/2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz', Complex.ofReal_pow]
    rw [linear, if_pos ha, he, ← mul_sub, ← map_sub, sub_sub_sub_cancel_right,
      norm_div, norm_mul, Complex.norm_conj, hz', Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_left₀ _ hr.ne']
  · rw [linear, if_neg ha]

private theorem linear_center (n : ℕ) (a : ℂ) :
    (if ‖a‖ ≤ (2 : ℝ)^n then (2 : ℝ) else 1) * ‖(5/2 : ℂ) - a‖ ≤ ‖linear n a (5/2)‖ := by
  by_cases ha : ‖a‖ ≤ (2 : ℝ)^n
  · have hr := circleRadius_pos n
    have ht : ‖(5/2 : ℂ) - a‖ ≤ (2 : ℝ)^n + 5/2 := by
      have h := norm_sub_le (5/2 : ℂ) a
      have hc : ‖(5/2 : ℂ)‖ = (5/2 : ℝ) := by norm_num [norm_div]
      linarith
    rw [if_pos ha, linear, if_pos ha, sub_self, zero_mul, sub_zero, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.le, sq, mul_div_cancel_right₀ _ hr.ne']
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  · rw [if_neg ha, one_mul, linear, if_neg ha]

private def product (n : ℕ) (s : Multiset ℂ) (z : ℂ) : ℂ :=
  (s.map (fun a => linear n a z)).prod

private theorem product_diff (n : ℕ) (s : Multiset ℂ) : Differentiable ℂ (product n s) := by
  induction s using Multiset.induction_on with
  | empty =>
    change Differentiable ℂ (fun z => product n 0 z)
    simp only [product, Multiset.map_zero, Multiset.prod_zero]
    exact differentiable_const _
  | cons a s ih =>
    have he : product n (a ::ₘ s) = fun z => linear n a z * product n s z := by
      funext z
      simp only [product, Multiset.map_cons, Multiset.prod_cons]
    rw [he]
    exact (linear_diff n a).mul ih

private theorem product_sphere (n : ℕ) (s : Multiset ℂ) (z : ℂ)
    (hz : z ∈ sphere (5/2 : ℂ) (circleRadius n)) :
    ‖product n s z‖ = ‖(s.map (z - ·)).prod‖ := by
  unfold product
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, linear_sphere n a z hz, ih]

private theorem count_cons (n : ℕ) (a : ℂ) (s : Multiset ℂ) :
    (2 : ℝ)^diskCount (a ::ₘ s) n =
      (if ‖a‖ ≤ (2 : ℝ)^n then (2 : ℝ) else 1) * 2^diskCount s n := by
  by_cases ha : ‖a‖ ≤ (2 : ℝ)^n
  · simp [diskCount, Multiset.filter_cons, ha, pow_succ, mul_comm]
  · simp [diskCount, Multiset.filter_cons, ha]

private theorem product_center (n : ℕ) (s : Multiset ℂ) :
    (2 : ℝ)^diskCount s n * ‖(s.map ((5/2 : ℂ) - ·)).prod‖ ≤ ‖product n s (5/2)‖ := by
  unfold product
  induction s using Multiset.induction_on with
  | empty => simp [diskCount]
  | cons a s ih =>
    rw [count_cons]
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (linear_center n a) ih (by positivity) (norm_nonneg _)

/-- Finite Jensen estimate for a normalized polynomial. The inequality
also holds if some roots lie on either circle. -/
theorem count_le (p : Polynomial ℂ) (hp : p.eval (5/2) = 1) (n : ℕ) {M : ℝ}
    (hM : ∀ z ∈ sphere (5/2 : ℂ) (circleRadius n), ‖p.eval z‖ ≤ M) :
    (2 : ℝ)^diskCount p.roots n ≤ M := by
  let G := fun z => p.leadingCoeff * product n p.roots z
  have hd : Differentiable ℂ G := (product_diff n p.roots).const_mul _
  have hb : ∀ z ∈ frontier (ball (5/2 : ℂ) (circleRadius n)), ‖G z‖ ≤ M := by
    intro z hz
    have hs := frontier_ball_subset_sphere hz
    have h := hM z hs
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots z, norm_mul] at h
    change ‖p.leadingCoeff * product n p.roots z‖ ≤ M
    rwa [norm_mul, product_sphere n p.roots z hs]
  have hx : (5/2 : ℂ) ∈ closure (ball (5/2 : ℂ) (circleRadius n)) :=
    subset_closure (mem_ball_self (circleRadius_pos n))
  have hg := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl hb hx
  calc
    (2 : ℝ)^diskCount p.roots n = 2^diskCount p.roots n * ‖p.eval (5/2)‖ := by
      rw [hp, norm_one, mul_one]
    _ ≤ ‖G (5/2)‖ := by
      unfold G
      rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (product_center n p.roots) (norm_nonneg _)
    _ ≤ M := hg

end Counting

theorem EulerData.degree_le (E : EulerData) (X : ℕ) : (E.poly X).natDegree ≤ degree X := by
  unfold EulerData.poly
  refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact Finset.mem_range.mp hk

/-- Only circles with 2^n at most the Taylor cutoff require an analytic
bound. Beyond it the global degree estimate is stronger. -/
def CircleGrowth (E : EulerData) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 2 ≤ q ∧ q < 4 ∧ ∀ᶠ X in atTop, ∀ n : ℕ,
    (2 : ℝ)^n ≤ scale X → ∀ z ∈ sphere (5/2 : ℂ) (circleRadius n),
      ‖(E.poly X).eval z‖ ≤ 3 * Real.exp (C * q^n)

theorem CircleGrowth.dyadic {E : EulerData} (h : CircleGrowth E) : DyadicCount E := by
  obtain ⟨C, q, _, hq, hq4, hbound⟩ := h
  let K := max 1 ((Real.log 3 + C) / Real.log 2)
  have hk : 1 ≤ K := le_max_left _ _
  have hq1 : 1 ≤ q := by linarith
  refine ⟨K, q, zero_le_one.trans hk, by linarith, hq4, ?_⟩
  filter_upwards [hbound] with X hb
  intro n
  have hqpow : 1 ≤ q^n := one_le_pow₀ hq1
  by_cases hx : (2 : ℝ)^n ≤ scale X
  · have hlog := Real.log_le_log (by positivity)
      (Counting.count_le _ (E.eval_center X) n (hb n hx))
    rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    refine le_of_mul_le_mul_right ?_ h2
    calc
      _ ≤ Real.log 3 + C * q^n := hlog
      _ ≤ (Real.log 3 + C) * q^n := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right h3 hqpow) le_rfl
      _ ≤ (K * Real.log 2) * q^n :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp (le_max_right _ _)) (by linarith)
      _ = K * q^n * Real.log 2 := by ring
  · have hcount : diskCount (E.poly X).roots n ≤ degree X :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        ((Polynomial.card_roots' _).trans (E.degree_le X))
    calc
      _ ≤ scale X := Nat.cast_le.mpr hcount
      _ ≤ (2 : ℝ)^n := le_of_not_ge hx
      _ ≤ q^n := pow_le_pow_left₀ (by norm_num) hq n
      _ ≤ K * q^n := le_mul_of_one_le_left (by linarith) hk

end Secondgen.Admission.OddURH.GrandReadout

end
