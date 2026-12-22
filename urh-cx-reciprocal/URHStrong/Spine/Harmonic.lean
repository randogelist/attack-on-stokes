import URHStrong.Spine.Moments

/-! Exact harmonic and pole contributions. In the pole integral we use
u = t² from the outset, so the high part has the majorant 2 W / t². -/

set_option autoImplicit false
noncomputable section
namespace URHStrong.Moments
open Finset MeasureTheory
open scoped Interval
variable {m : ℕ}

private def J (n : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range n, u^j

private theorem J_mul (n : ℕ) (u : ℝ) :
    (1-u) * J n u = 1-u^n := by
  induction n with
  | zero => simp [J]
  | succ n ih =>
    unfold J at *
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem J_int (n : ℕ) :
    (URHConditional.harmonic n : ℝ) = ∫ u in (0:ℝ)..1, J n u := by
  unfold J
  rw [unit_sum (range n) (fun j u => u^j) (by intro j; fun_prop)]
  simp only [unit_pow]
  unfold URHConditional.harmonic
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_insert, mem_Icc]
      omega
    rw [eq, sum_insert (show n+1 ∉ Icc 1 n by simp), sum_range_succ, Rat.cast_add, ih]
    push_cast
    ring

theorem harmonic_lower (v : Fin m → ℚ) :
    W v / 2 ≤ F v (fun i => (URHConditional.harmonic (6+i) : ℝ)) := by
  let f := fun u : ℝ => F v (fun i => J (6+i) u)
  have hc : Continuous f := by unfold f F J; fun_prop
  have he (u : ℝ) : (1-u) * f u = W v - u^6 * B v u := by
    change (1-u) * F v (fun i => J (6+i) u) = _
    rw [← F_mul]
    simp only [J_mul, pow_add]
    rw [F_sub, F_mul, ← B_eq, ← B_one v, B_eq v 1]
    simp only [one_pow]
  simp_rw [J_int]
  rw [F_int v (fun i => J (6+i)) (by intro i; unfold J; fun_prop)]
  calc
    _ = ∫ _u in (0:ℝ)..1, W v / 2 := by simp
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) ?_
      intro u hu
      have h := hu.1.le
      have hw := W_nn v
      have hb : 2 * u^6 * B v u ≤ (1+u) * W v := by
        apply le_of_sq_le_sq _ (by positivity)
        have h1 := mul_le_mul_of_nonneg_left (B_sq v h hu.2.le) h
        calc
          _ = 4 * (u * (u^11 * B v u ^ 2)) := by ring
          _ ≤ 4 * (u * W v ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ 4 * (u * W v ^ 2) + ((1-u)*W v)^2 := le_add_of_nonneg_right (sq_nonneg _)
          _ = _ := by ring
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hu.2)
      change (1-u)*(W v/2) ≤ (1-u)*f u
      rw [he]
      linarith

def pole (v : Fin m → ℚ) : ℝ :=
  F v (fun i => 1 / (5 + (i : ℝ)))

private def integrand (v : Fin m → ℚ) (t : ℝ) : ℝ :=
  2*t^9 * B v (t^2)

private theorem pole_int (v : Fin m → ℚ) :
    pole v = ∫ t in (0:ℝ)..1, integrand v t := by
  have he (i : ℕ) :
      1 / (5 + (i : ℝ)) = ∫ t in (0:ℝ)..1, 2*t^(9+2*i) := by
    rw [intervalIntegral.integral_const_mul, unit_pow]
    push_cast
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    field_simp
    <;> ring
  unfold pole
  simp_rw [he]
  rw [F_int v (fun i t => 2*t^(9+2*i)) (by intro i; fun_prop)]
  apply unit_congr
  intro t
  unfold integrand
  rw [B_eq, ← F_mul]
  simp only [pow_add, pow_mul, mul_assoc]

private theorem pole_low (v : Fin m → ℚ) (a M : ℝ) (ha : 0 ≤ a)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) a, |B v (t^2)| ≤ M) :
    |∫ t in (0:ℝ)..a, integrand v t| ≤ M * a^10 / 5 := by
  have hf : Continuous (integrand v) := by unfold integrand; fun_prop
  calc
    _ ≤ ∫ t in (0:ℝ)..a, |integrand v t| :=
      intervalIntegral.abs_integral_le_integral_abs ha
    _ ≤ ∫ t in (0:ℝ)..a, (2*M)*t^9 := by
      refine int_le ha hf.abs ?_ ?_
      · fun_prop
      intro t ht
      have := ht.1
      unfold integrand
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*t^9)]
      exact (mul_le_mul_of_nonneg_left (hb t ht) (by positivity : 0 ≤ 2*t^9)).trans_eq (by ring)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      <;> ring

private theorem pole_high (v : Fin m → ℚ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    |∫ t in a..1, integrand v t| ≤ 2 * W v * (a⁻¹ - 1) := by
  have hf : Continuous (integrand v) := by unfold integrand; fun_prop
  have hz : (0 : ℝ) ∉ Set.uIcc a 1 := by
    rw [Set.uIcc_of_le ha1]
    exact fun h => (not_le_of_gt ha) h.1
  have hc : ContinuousOn (fun t : ℝ => (2 * W v) * t^(-2:ℤ)) (Set.uIcc a 1) := by
    have hne : ∀ t ∈ Set.uIcc a 1, t ≠ (0:ℝ) := by
      intro t ht he
      subst t
      exact hz ht
    exact continuousOn_const.mul
      (continuousOn_id.zpow₀ (-2 : ℤ) (fun t ht => Or.inl (hne t ht)))
  calc
    _ ≤ ∫ t in a..1, |integrand v t| :=
      intervalIntegral.abs_integral_le_integral_abs ha1
    _ ≤ ∫ t in a..1, (2*W v)*t^(-2:ℤ) := by
      apply intervalIntegral.integral_mono_on ha1
        (hf.abs.intervalIntegrable _ _) hc.intervalIntegrable
      intro t ht
      have h := ha.trans_le ht.1
      have hb : t^11 * |B v (t^2)| ≤ W v := by
        apply le_of_sq_le_sq _ (W_nn v)
        rw [mul_pow, sq_abs, ← pow_mul, show (11 : ℕ) * 2 = 2 * 11 by decide, pow_mul]
        exact B_sq v (sq_nonneg t) (pow_le_one₀ h.le ht.2)
      unfold integrand
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*t^9),
        zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
      calc
        _ = 2 * (t^11 * |B v (t^2)|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      apply congrArg (fun z : ℝ => 2 * W v * z)
      rw [integral_zpow (n := -2) (Or.inr ⟨by norm_num, hz⟩)]
      norm_num <;> ring

theorem pole_bound (v : Fin m → ℚ) (a M : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) a, |B v (t^2)| ≤ M) :
    |pole v| ≤ M * a^10 / 5 + 2 * W v * (a⁻¹ - 1) := by
  have hf : Continuous (integrand v) := by unfold integrand; fun_prop
  rw [pole_int, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a 1)]
  exact (abs_add_le _ _).trans (add_le_add (pole_low v a M ha.le hb)
    (pole_high v a ha ha1))

end URHStrong.Moments
end
