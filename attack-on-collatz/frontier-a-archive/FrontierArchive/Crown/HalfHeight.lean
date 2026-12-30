import FrontierArchive.Imports

/-!
The inverse operator for the shortcut Collatz map, together with an exact
half-height contraction certificate.  All statements include the input zero;
applications to Collatz trajectories can restrict to positive inputs.
-/

noncomputable section

namespace CollatzHalfHeight

/-- The three residue weights, indexed by the residue modulo three. -/
def v (n : Nat) : ℝ :=
  if n % 3 = 0 then 1 else if n % 3 = 1 then 3 else 4

/-- The half-height weight. -/
noncomputable def W (n : Nat) : ℝ := Real.sqrt (n : ℝ) * v n

/-- The exact inverse operator for the shortcut Collatz map. -/
def invOp (f : Nat → ℝ) (m : Nat) : ℝ :=
  f (2 * m) + if m % 3 = 2 then f ((2 * m - 1) / 3) else 0

theorem v_ge_one (n : Nat) : (1 : ℝ) ≤ v n := by
  unfold v
  split_ifs <;> norm_num

theorem v_nonneg (n : Nat) : (0 : ℝ) ≤ v n := by
  have h := v_ge_one n
  linarith

theorem v_le_four (n : Nat) : v n ≤ (4 : ℝ) := by
  unfold v
  split_ifs <;> norm_num

theorem W_nonneg (n : Nat) : (0 : ℝ) ≤ W n := by
  exact mul_nonneg (Real.sqrt_nonneg _) (v_nonneg n)

theorem sqrt_le_W (n : Nat) : Real.sqrt (n : ℝ) ≤ W n := by
  unfold W
  have h := mul_le_mul_of_nonneg_left (v_ge_one n)
    (Real.sqrt_nonneg (n : ℝ))
  simpa only [mul_one] using h

theorem W_le_four_sqrt (n : Nat) : W n ≤ 4 * Real.sqrt (n : ℝ) := by
  unfold W
  calc
    Real.sqrt (n : ℝ) * v n ≤ Real.sqrt (n : ℝ) * 4 :=
      mul_le_mul_of_nonneg_left (v_le_four n) (Real.sqrt_nonneg _)
    _ = 4 * Real.sqrt (n : ℝ) := by ring

theorem invOp_mono {f g : Nat → ℝ}
    (hfg : ∀ n, f n ≤ g n) (m : Nat) : invOp f m ≤ invOp g m := by
  unfold invOp
  by_cases hm : m % 3 = 2
  · simp only [hm, if_true]
    exact add_le_add (hfg _) (hfg _)
  · simp only [hm, if_false, add_zero]
    exact hfg _

/-- A rational bound for the height of the even predecessor. -/
theorem sqrt_double_le (m : Nat) :
    Real.sqrt ((2 * m : Nat) : ℝ) ≤ (10 / 7 : ℝ) * Real.sqrt (m : ℝ) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have ha : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hsqa : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm
  have hsqb : (Real.sqrt ((2 * m : Nat) : ℝ)) ^ 2 = 2 * (m : ℝ) := by
    calc
      (Real.sqrt ((2 * m : Nat) : ℝ)) ^ 2 = ((2 * m : Nat) : ℝ) :=
        Real.sq_sqrt (by positivity)
      _ = 2 * (m : ℝ) := by norm_num
  by_contra hn
  have hlt : (10 / 7 : ℝ) * Real.sqrt (m : ℝ) <
      Real.sqrt ((2 * m : Nat) : ℝ) := lt_of_not_ge hn
  have hsum : 0 < Real.sqrt ((2 * m : Nat) : ℝ) +
      (10 / 7 : ℝ) * Real.sqrt (m : ℝ) := by
    nlinarith
  have hprod : 0 <
      (Real.sqrt ((2 * m : Nat) : ℝ) - (10 / 7 : ℝ) * Real.sqrt (m : ℝ)) *
      (Real.sqrt ((2 * m : Nat) : ℝ) + (10 / 7 : ℝ) * Real.sqrt (m : ℝ)) :=
    mul_pos (sub_pos.mpr hlt) hsum
  nlinarith

/-- A rational bound for the height of the possible odd predecessor.
It is valid without assuming that the odd predecessor branch is active. -/
theorem sqrt_odd_parent_le (m : Nat) :
    Real.sqrt (((2 * m - 1) / 3 : Nat) : ℝ) ≤
      (5 / 6 : ℝ) * Real.sqrt (m : ℝ) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have ha : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hsqa : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm
  have hsqb : (Real.sqrt (((2 * m - 1) / 3 : Nat) : ℝ)) ^ 2 =
      (((2 * m - 1) / 3 : Nat) : ℝ) := Real.sq_sqrt (by positivity)
  have hnat : 3 * ((2 * m - 1) / 3) ≤ 2 * m := by omega
  have hbound : (3 : ℝ) * (((2 * m - 1) / 3 : Nat) : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast hnat
  by_contra hn
  have hlt : (5 / 6 : ℝ) * Real.sqrt (m : ℝ) <
      Real.sqrt (((2 * m - 1) / 3 : Nat) : ℝ) := lt_of_not_ge hn
  have hsum : 0 < Real.sqrt (((2 * m - 1) / 3 : Nat) : ℝ) +
      (5 / 6 : ℝ) * Real.sqrt (m : ℝ) := by
    nlinarith
  have hprod : 0 <
      (Real.sqrt (((2 * m - 1) / 3 : Nat) : ℝ) -
        (5 / 6 : ℝ) * Real.sqrt (m : ℝ)) *
      (Real.sqrt (((2 * m - 1) / 3 : Nat) : ℝ) +
        (5 / 6 : ℝ) * Real.sqrt (m : ℝ)) :=
    mul_pos (sub_pos.mpr hlt) hsum
  nlinarith

/-- Exact rational certificate for the discounted inverse operator.
The pointwise factor is `20 / 21`, and the underlying weight is `sqrt n * v n`. -/
theorem HALF_HEIGHT_CONTRACTION (m : Nat) :
    (1 / 2 : ℝ) * invOp W m ≤ (20 / 21 : ℝ) * W m := by
  have hs : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have he : W (2 * m) ≤
      ((10 / 7 : ℝ) * Real.sqrt (m : ℝ)) * v (2 * m) := by
    unfold W
    exact mul_le_mul_of_nonneg_right (sqrt_double_le m) (v_nonneg _)
  have ho : W ((2 * m - 1) / 3) ≤ (10 / 3 : ℝ) * Real.sqrt (m : ℝ) := by
    have h₁ := W_le_four_sqrt ((2 * m - 1) / 3)
    have h₂ := sqrt_odd_parent_le m
    nlinarith
  have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with hm | hm | hm
  · have hdouble : (2 * m) % 3 = 0 := by omega
    have hvdouble : v (2 * m) = 1 := by simp [v, hdouble]
    have hw : W m = Real.sqrt (m : ℝ) := by simp [W, v, hm]
    have hnot : m % 3 ≠ 2 := by omega
    simp only [invOp, hnot, if_false, add_zero]
    rw [hw]
    rw [hvdouble] at he
    nlinarith
  · have hdouble : (2 * m) % 3 = 2 := by omega
    have hvdouble : v (2 * m) = 4 := by simp [v, hdouble]
    have hw : W m = 3 * Real.sqrt (m : ℝ) := by
      simp [W, v, hm, mul_comm]
    have hnot : m % 3 ≠ 2 := by omega
    simp only [invOp, hnot, if_false, add_zero]
    rw [hw]
    rw [hvdouble] at he
    nlinarith
  · have hdouble : (2 * m) % 3 = 1 := by omega
    have hvdouble : v (2 * m) = 3 := by simp [v, hdouble]
    have hw : W m = 4 * Real.sqrt (m : ℝ) := by
      simp [W, v, hm, mul_comm]
    simp only [invOp, hm, if_true]
    rw [hw]
    rw [hvdouble] at he
    nlinarith

end CollatzHalfHeight
