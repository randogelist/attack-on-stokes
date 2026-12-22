import UniversalRows

/-! The Laguerre difference and its derivative, from the frozen finite sum. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment Finset

private theorem lag_succ_sub (j : ℕ) (x : ℝ) :
    lag (j+1) x - lag j x =
      (∑ i ∈ range j, (j.choose (i+1) : ℝ) * (-x)^(i+1) / ((i+1).factorial : ℝ)) + 1 := by
  have splitSum : lag (j+1) x =
      (∑ i ∈ range (j+1), (j.choose i : ℝ) * (-x)^i / (i.factorial : ℝ)) +
      (∑ i ∈ range (j+1), (j.choose (i+1) : ℝ) * (-x)^i / (i.factorial : ℝ)) := by
    rw [lag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, add_div]
  have tail : (∑ i ∈ range (j+1),
      (j.choose (i+1) : ℝ) * (-x)^i / (i.factorial : ℝ)) = lag j x := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)]
    simp [lag]
  rw [splitSum, tail, add_sub_cancel_right, Finset.sum_range_succ']
  simp

theorem lag_zero (j : ℕ) : lag j 0 = (j : ℝ) := by
  induction j with
  | zero => simp [lag]
  | succ j ih =>
    have h := lag_succ_sub j 0
    simp [pow_succ, ih] at h
    rw [Nat.cast_succ]
    linarith only [h]

private theorem lag_term_deriv (i : ℕ) (c x : ℝ) :
    HasDerivAt (fun y : ℝ => c * (-y)^(i+1) / ((i+1).factorial : ℝ))
      (-(c * (-x)^i / (i.factorial : ℝ))) x := by
  have hn : HasDerivAt (fun y : ℝ => -y) (-1) x := hasDerivAt_neg' x
  have eq : c * (((i+1 : ℕ) : ℝ) * (-x)^(i+1-1) * (-1)) / ((i+1).factorial : ℝ) =
      -(c * (-x)^i / (i.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hi : ((i+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp <;> ring
  rw [← eq]
  exact ((hn.pow (i+1)).const_mul c).div_const _

theorem lag_step (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => lag (j+1) y - lag j y) (-lag j x) x := by
  have h := HasDerivAt.fun_sum (u := range j)
    (A := fun i y => (j.choose (i+1) : ℝ) * (-y)^(i+1) / ((i+1).factorial : ℝ))
    (A' := fun i => -((j.choose (i+1) : ℝ) * (-x)^i / (i.factorial : ℝ)))
    (x := x) (fun i _ => lag_term_deriv i _ x)
  rw [Finset.sum_neg_distrib] at h
  simp_rw [lag_succ_sub]
  exact h.add_const (1 : ℝ)

end CutConstruction
end
