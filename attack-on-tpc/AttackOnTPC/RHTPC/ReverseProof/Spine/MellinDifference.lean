import AttackOnTPC.RHTPC.Spine.MellinRates
import AttackOnTPC.RHTPC.Spine.LogSignal

/-!
# Discrete input to the Mellin identity

The bounded rounding error is kept as a first difference. The last theorem
is the finite summation by parts formula before passing to a Dirichlet series.
Both terms at the upper endpoint are explicit.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def mellinError (n : ℕ) : ℝ := (⌊C n⌋₊ : ℝ) - logCount n

def mellinMain (n : ℕ) : ℝ :=
  (Real.log n)⁻¹ - (if n.Prime then (1 : ℝ) else 0)

theorem mellinError_bound (n : ℕ) : |mellinError n| ≤ sampleConstant := by
  by_cases hn : 2 ≤ n
  · rw [mellinError, abs_sub_comm]
    exact logCount_floor_error hn
  · simpa [mellinError, C, logCount, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hn)] using
      sampleConstant_nonneg

private theorem mellin_insert {n : ℕ} (hn : 2 ≤ n) :
    Finset.Icc 2 n = insert n (Finset.Icc 2 (n-1)) := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private theorem mellin_sum_sub (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 n, f j) - (∑ j ∈ Finset.Icc 2 (n-1), f j) = f n := by
  have hn' : n ∉ Finset.Icc 2 (n-1) := by
    intro hi
    have := (Finset.mem_Icc.mp hi).2
    omega
  rw [mellin_insert hn, Finset.sum_insert hn', add_sub_cancel_right]

private theorem mellin_prime_jump {n : ℕ} (hn : 2 ≤ n) :
    (primeCount n : ℝ) - (primeCount (n-1) : ℝ) =
      if n.Prime then (1 : ℝ) else 0 := by
  have hn' : n ∉ (Finset.Icc 2 (n-1)).filter Nat.Prime := by
    intro hi
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    omega
  unfold primeCount
  by_cases hp : n.Prime
  · have hs : (Finset.Icc 2 n).filter Nat.Prime =
        insert n ((Finset.Icc 2 (n-1)).filter Nat.Prime) := by
      rw [mellin_insert hn]
      ext i
      by_cases hi : i = n <;> simp [hi, hp]
    rw [hs, Finset.card_insert_of_notMem hn', if_pos hp, Nat.cast_add, Nat.cast_one]
    ring
  · have hs : (Finset.Icc 2 n).filter Nat.Prime = (Finset.Icc 2 (n-1)).filter Nat.Prime := by
      rw [mellin_insert hn]
      ext i
      by_cases hi : i = n <;> simp [hi, hp]
    rw [hs, sub_self, if_neg hp]

theorem mellin_first_difference (n : ℕ) :
    U n - U (n-1) = (⌊C n⌋₊ : ℝ) - (primeCount n : ℝ) := by
  by_cases hn : 2 ≤ n
  · exact mellin_sum_sub (fun j => (⌊C j⌋₊ : ℝ) - (primeCount j : ℝ)) hn
  · simp [U, C, primeCount, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hn),
      Finset.Icc_eq_empty_of_lt (show n-1 < 2 by omega)]

theorem mellin_second_difference {n : ℕ} (hn : 2 ≤ n) :
    (U n - U (n-1)) - (U (n-1) - U (n-2)) =
      mellinMain n + (mellinError n - mellinError (n-1)) := by
  have hlog : logCount n - logCount (n-1) = (Real.log n)⁻¹ :=
    mellin_sum_sub (fun j => (Real.log j)⁻¹) hn
  rw [show n-2 = n-1-1 by omega, mellin_first_difference n, mellin_first_difference (n-1)]
  unfold mellinMain mellinError
  linarith only [hlog, mellin_prime_jump hn]

def mellinLinearConstant : ℝ := 1 + (Real.log 2)⁻¹ + sampleConstant

theorem mellinLinearConstant_nonneg : 0 ≤ mellinLinearConstant :=
  add_nonneg (add_nonneg zero_le_one
    (inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))) sampleConstant_nonneg

theorem mellin_first_difference_bound (n : ℕ) :
    |U n - U (n-1)| ≤ mellinLinearConstant * (n : ℝ) := by
  by_cases hn : 1 ≤ n
  · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hp : (primeCount n : ℝ) ≤ n := by
      apply Nat.cast_le.mpr
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : logCount n ≤ (n : ℝ) * (Real.log 2)⁻¹ := by
      calc
        _ ≤ ∑ _j ∈ Finset.Icc 2 n, (Real.log 2)⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          exact inv_anti₀ hl (Real.log_le_log (by norm_num) h2)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (inv_nonneg.mpr hl.le)
    have he := (abs_le.mp (mellinError_bound n)).2
    unfold mellinError at he
    have he' := le_mul_of_one_le_right sampleConstant_nonneg hn'
    have hlog' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (inv_nonneg.mpr hl.le)
    rw [mellin_first_difference]
    rw [mellinLinearConstant, add_mul, add_mul, one_mul, mul_comm (Real.log 2)⁻¹]
    apply abs_le.mpr
    constructor
    · linarith only [hp, hlog', he', sampleConstant_nonneg, Nat.cast_nonneg (α := ℝ) ⌊C n⌋₊]
    · linarith only [hlog, he, he', hn', Nat.cast_nonneg (α := ℝ) (primeCount n)]
  · have : n = 0 := by omega
    simp [this]

theorem mellin_quadratic_bound (n : ℕ) :
    |U n| ≤ mellinLinearConstant * (n : ℝ)^2 := by
  unfold U
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 2 n, mellinLinearConstant * (n : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← mellin_first_difference j]
      exact (mellin_first_difference_bound j).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2)
          mellinLinearConstant_nonneg)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n+1-2 ≤ n by omega))
        (mul_nonneg mellinLinearConstant_nonneg (Nat.cast_nonneg _))).trans_eq ?_
      ring

/-- Exact discrete integration by parts. The weight can in particular be
    chosen as n ↦ n^(-s). The main sum, the rounding correction and the
    two boundary terms are kept separate for continuation estimates. -/
theorem mellin_sum_by_parts (g : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, (mellinMain n : ℂ) * g n) =
      (∑ n ∈ Finset.Icc 2 N,
        ((U n : ℂ) * (g n - 2 * g (n+1) + g (n+2)) -
         (mellinError n : ℂ) * (g n - g (n+1)))) +
      ((U N - U (N-1) - mellinError N : ℝ) : ℂ) * g (N+1) +
      (U N : ℂ) * (g (N+1) - g (N+2)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [U, mellinError, C, logCount,
      Finset.Icc_eq_empty_of_lt (by decide : (1 : ℕ) < 2),
      Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 2)]
  | succ N hN ih =>
    have h2 : 2 ≤ N+1 := by omega
    have hin : Finset.Icc 2 (N+1) = insert (N+1) (Finset.Icc 2 N) := by
      simpa only [Nat.add_sub_cancel] using mellin_insert h2
    have hnew : N+1 ∉ Finset.Icc 2 N := by simp
    have hstep : mellinMain (N+1) =
        (U (N+1) - U N) - (U N - U (N-1)) - (mellinError (N+1) - mellinError N) := by
      have hs := mellin_second_difference h2
      rw [Nat.add_sub_cancel, show N+1-2 = N-1 by omega] at hs
      linarith only [hs]
    simp only [hin, Finset.sum_insert hnew, ih, hstep, Nat.add_sub_cancel, Complex.ofReal_sub]
    ring

end AttackOnTPC.RHTPC
