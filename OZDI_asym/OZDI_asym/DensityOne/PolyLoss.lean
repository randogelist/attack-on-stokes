import OZDI_asym.DensityOne.WeightedRolle

/-!
# Polynomial bounds for weighted Rolle iteration

One differential step preserves the degree bound and increases the coefficient
bound by at most 3s+1. Evaluation on [0,s] costs at most (s+1)s^s. We use a
common exponential upper bound so that both losses can be counted together.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem poly_exponent_le {s : ℕ} (hs : 8 ≤ s) :
    (s : ℝ) + (s : ℝ) * (s : ℝ) ≤ (s : ℝ) ^ 5 := by
  have h8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : (s : ℝ) + 1 ≤ (s : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
  calc
    _ = (s : ℝ) * ((s : ℝ) + 1) := by ring
    _ ≤ (s : ℝ) * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (s : ℝ) ^ 3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ (s : ℝ)) (by decide : 3 ≤ 5)

theorem poly_step_bound {s l : ℕ} (hs : 8 ≤ s) (hl : l ≤ s) {H : ℝ}
    (hH : 0 ≤ H) (g : Polynomial ℝ) (hd : g.natDegree ≤ s)
    (hg : ∀ n, |g.coeff n| ≤ H) :
    (polyStep l g).natDegree ≤ s ∧
      ∀ n, |(polyStep l g).coeff n| ≤ H * Real.exp ((s : ℝ) ^ 5) := by
  have hd' : (polyStep l g).natDegree ≤ s := by
    unfold polyStep
    exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_derivative_le g).trans ((Nat.sub_le _ _).trans hd))
      ((Polynomial.natDegree_C_mul_le _ g).trans hd)
  refine ⟨hd', ?_⟩
  intro n
  by_cases hn : n ≤ s
  · have hn' : (n : ℝ) ≤ s := by exact_mod_cast hn
    have hl' : (l : ℝ) ≤ s := by exact_mod_cast hl
    have h8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
    have hcost : ((n : ℝ) + 1) + 2 * (l : ℝ) ≤ Real.exp ((s : ℝ) ^ 5) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [poly_exponent_le hs, sq_nonneg ((s : ℝ) - 2)]
    simp only [polyStep, Polynomial.coeff_add, Polynomial.coeff_derivative,
      Polynomial.coeff_C_mul, Nat.cast_add, Nat.cast_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
      abs_of_nonneg (by positivity : 0 ≤ 2 * (l : ℝ))]
    calc
      _ ≤ H * ((n : ℝ) + 1) + 2 * (l : ℝ) * H :=
        add_le_add (mul_le_mul_of_nonneg_right (hg _) (by positivity))
          (mul_le_mul_of_nonneg_left (hg _) (by positivity))
      _ = H * (((n : ℝ) + 1) + 2 * (l : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost hH
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd' (lt_of_not_ge hn)),
      abs_zero]
    exact mul_nonneg hH (Real.exp_pos _).le

theorem poly_eval_bound {s : ℕ} (hs : 8 ≤ s) {H : ℝ} (hH : 0 ≤ H)
    (g : Polynomial ℝ) (hd : g.natDegree ≤ s) (hg : ∀ n, |g.coeff n| ≤ H)
    {x : ℝ} (hx : 0 ≤ x ∧ x ≤ (s : ℝ)) :
    |g.eval x| ≤ H * Real.exp ((s : ℝ) ^ 5) := by
  have h8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (1 : ℝ) ≤ s := by linarith
  have hpow : (s : ℝ) ^ s ≤ Real.exp (s : ℝ) ^ s :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (s : ℝ)]) _
  have hcost : ((s : ℝ) + 1) * (s : ℝ) ^ s ≤ Real.exp ((s : ℝ) ^ 5) := by
    calc
      _ ≤ Real.exp (s : ℝ) * Real.exp (s : ℝ) ^ s :=
        mul_le_mul (Real.add_one_le_exp _) hpow (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((s : ℝ) + (s : ℝ) * (s : ℝ)) := by
        rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (poly_exponent_le hs)
  have hterm : ∀ n ∈ Finset.range (s + 1), |g.coeff n * x ^ n| ≤ H * (s : ℝ) ^ s := by
    intro n hn
    rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
    exact mul_le_mul (hg n)
      ((pow_le_pow_left₀ hx.1 hx.2 n).trans
        (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))
      (pow_nonneg hx.1 _) hH
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ = H * (((s : ℝ) + 1) * (s : ℝ) ^ s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost hH

end Secondgen.Admission.OZDIAsym.DensityOne

end
