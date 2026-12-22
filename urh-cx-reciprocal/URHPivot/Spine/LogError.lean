import URHPivot.Spine.PairEstimate

/-! The sample error depends on the power threshold, with no restriction on the grid size. -/
set_option autoImplicit false

namespace URHConditional.Pivot

open PairError

private theorem log_digit (c : Code) (m i : ℕ) (hm : 2 ≤ m)
    (hi : 2*m^4 ≤ 2^(5+i))
    (size : ∀ r : ℕ, 2 ≤ r → r ≤ m → |c.digit m r| ≤ 2 * (m:ℤ)^4 * (r:ℤ))
    (r : ℕ) (hr : 2 ≤ r) (hrm : r ≤ m) :
    |digitQ c m r / (r:ℚ)^(6+i)| ≤ 1 / (m:ℚ)^4 := by
  have hrp : 0 < r := by omega
  have hmp : 0 < m := by omega
  have d : 2 * m^4 * r ≤ r^(6+i) := by
    rw [show 6+i = 5+i+1 by omega, pow_succ]
    exact Nat.mul_le_mul_right r (hi.trans (Nat.pow_le_pow_left hr (5+i)))
  have bd : |(c.digit m r : ℚ)| ≤ (r:ℚ)^(6+i) := by
    have di : 2 * (m:ℤ)^4 * (r:ℤ) ≤ (r:ℤ)^(6+i) := by exact_mod_cast d
    exact_mod_cast (size r hr hrm).trans di
  unfold digitQ
  rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < (m:ℚ)^4),
    abs_of_pos (by positivity : 0 < (r:ℚ)^(6+i)), div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by simpa only [one_mul] using bd)) (by positivity)

theorem log_error (c : Code) (m i : ℕ) (hm : 2 ≤ m) (hi : 2*m^4 ≤ 2^(5+i))
    (size : ∀ r : ℕ, 2 ≤ r → r ≤ m → |c.digit m r| ≤ 2 * (m:ℤ)^4 * (r:ℤ)) :
    |sample c m i - ((c.bias:ℚ)*URHConditional.harmonic (6+i) +
      (c.pole:ℚ)/(5+(i:ℚ)))| ≤ 2 / (m:ℚ)^3 := by
  have hmp : 0 < m := by omega
  have hp : (0:ℚ) < m := by exact_mod_cast hmp
  have hcard : (Finset.Icc 2 m).card ≤ m := by rw [Nat.card_Icc]; omega
  have hpart : |partialQ c m i m| ≤ 1 / (m:ℚ)^3 := by
    unfold partialQ
    calc
      _ ≤ ∑ r ∈ Finset.Icc 2 m, |digitQ c m r / (r:ℚ)^(6+i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 2 m, (1:ℚ) / (m:ℚ)^4 := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact log_digit c m i hm hi size r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      _ = ((Finset.Icc 2 m).card:ℚ) * (1 / (m:ℚ)^4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m:ℚ) * (1 / (m:ℚ)^4) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by field_simp
  have eq : sample c m i - ((c.bias:ℚ)*URHConditional.harmonic (6+i) +
      (c.pole:ℚ)/(5+(i:ℚ))) =
        (sample c m i - rawSample c m i) + (-partialQ c m i m) := by
    unfold rawSample
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (rounding c m i hm) hpart).trans ?_
  exact le_of_eq (by ring)

end URHConditional.Pivot

#print axioms URHConditional.Pivot.log_error
