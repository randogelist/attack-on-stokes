import URHConditional.Spine.S01.Spine.Full
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A second, independent coefficient bound. Allow roots up to the
square root of their local norm. Only count roots contributing to the
same integer power, including those at ramified places. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.Full

structure LocalFactors.Growth (L : LocalFactors) : Prop where
  localSize : ∀ q : ℕ, 2 ≤ q → ∀ z ∈ L.roots q, ‖z‖^2 ≤ (q : ℝ)
  count : ∀ a : ℕ, 2 ≤ a →
    (∑ q ∈ Finset.Icc 2 a, ∑ e ∈ Finset.Icc 1 a,
      if q^e = a then (L.roots q).length else 0) ≤ L.degreeBound

private theorem log_le_root (x : ℝ) (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hp := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 2 by positivity)
  rw [Real.log_div hp.ne' (by norm_num), Real.log_sqrt hx.le] at h
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem sum_bound (q e a : ℕ) (he : q^e = a)
    (l : List ℂ) (h : ∀ z ∈ l, ‖z‖^2 ≤ (q : ℝ)) :
    |(l.map (fun z => (z^e).re)).sum| ≤ (l.length : ℝ) * Real.sqrt a := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz : |(z^e).re| ≤ Real.sqrt a := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_pow]
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul, Nat.mul_comm e 2, pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) (h z (by simp)) e).trans
        (le_of_eq (by exact_mod_cast he))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm _ (Real.sqrt a)]
    exact (abs_add_le _ _).trans (add_le_add hz (ih (fun u hu => h u (by simp [hu]))))

theorem LocalFactors.bound_of_growth (L : LocalFactors) (h : L.Growth)
    (a : ℕ) (ha : 2 ≤ a) :
    |L.coefficient a| ≤ ((L.degreeBound + 1 : ℕ) : ℝ) * a := by
  unfold LocalFactors.coefficient
  calc
    _ ≤ (∑ q ∈ Finset.Icc 2 a, ∑ e ∈ Finset.Icc 1 a,
        if q^e = a then ((L.roots q).length : ℝ) else 0) * a := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
      have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hlog : Real.log q ≤ Real.sqrt a :=
        (log_le_root _ (by linarith : 0 < (q : ℝ))).trans
          (Real.sqrt_le_sqrt (by exact_mod_cast hu))
      by_cases he : q^e = a
      · rw [if_pos he, if_pos he, abs_mul, abs_of_nonneg (Real.log_nonneg hq')]
        refine (mul_le_mul hlog (sum_bound q e a he (L.roots q) (h.localSize q hl))
          (abs_nonneg _) (Real.sqrt_nonneg _)).trans ?_
        rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt (by positivity)]
      · simp [he]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hu := (h.count a ha).trans (Nat.le_succ _)
      have hu' := (Nat.cast_le (α := ℝ)).mpr hu
      push_cast at hu'
      simpa only [apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero, Nat.cast_add, Nat.cast_one] using hu'

end URHConditional.S01Core.Full
end

#print axioms URHConditional.S01Core.Full.LocalFactors.bound_of_growth
