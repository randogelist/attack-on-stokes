import CollatzNaturalClock.Spine.Defs

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The arithmetic test is exact at every ordinary vertex, even at zero. -/
theorem step_test_iff_real (n j u : ℕ) :
    4 ^ j * u ^ 3 < 3 ^ j * n ^ 3 ↔
      (u : ℝ) < (n : ℝ) * Real.exp (-(j : ℝ) / g₀) := by
  have hc : 4 ^ j * u ^ 3 < 3 ^ j * n ^ 3 ↔
      (4 : ℝ) ^ j * (u : ℝ) ^ 3 < (3 : ℝ) ^ j * (n : ℝ) ^ 3 := by
    norm_cast
  rw [hc]
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul]
    exact iff_of_false (not_lt_of_ge (by positivity)) (not_lt_of_ge (by positivity))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hu : u = 0
  · subst u
    simp only [Nat.cast_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero]
    exact iff_of_true (by positivity) (by positivity)
  have hu' : 0 < (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu
  rw [← Real.log_lt_log_iff (show 0 < (4 : ℝ) ^ j * (u : ℝ) ^ 3 by positivity)
        (show 0 < (3 : ℝ) ^ j * (n : ℝ) ^ 3 by positivity),
      ← Real.log_lt_log_iff hu' (mul_pos hn' (Real.exp_pos (-(j : ℝ) / g₀))),
      Real.log_mul (by positivity : (4 : ℝ) ^ j ≠ 0) (by positivity : (u : ℝ) ^ 3 ≠ 0),
      Real.log_mul (by positivity : (3 : ℝ) ^ j ≠ 0) (by positivity : (n : ℝ) ^ 3 ≠ 0),
      Real.log_mul hn'.ne' (Real.exp_pos (-(j : ℝ) / g₀)).ne', Real.log_exp,
      g₀, div_div_eq_mul_div (-(j : ℝ)) 3 (Real.log (4 / 3)),
      Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem pass_iff_realPass (n t : ℕ) : Pass n t ↔ RealPass n t := by
  simp only [Pass, RealPass, step_test_iff_real]

theorem count_eq_realCount (N : ℕ) : count N = realCount N := by
  classical
  unfold count selected realCount
  apply congrArg Finset.card
  apply Finset.ext
  intro n
  simp only [Finset.mem_filter, Good, pass_iff_realPass]

/-- Bracket the natural logarithm by the dyadic order, without rounding N. -/
private theorem bracket_log {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.log N ∧
    (L N : ℝ) * Real.log 2 ≤ Real.log N ∧
    Real.log N ≤ (2 * Real.log 2) * (L N : ℝ) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans hn
  have hL : 1 ≤ L N := by
    change 1 ≤ Nat.log 2 N
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN)
  have hl : (1 : ℝ) ≤ L N := by exact_mod_cast hL
  have hlower : (2 : ℝ) ^ L N ≤ N := by
    unfold L
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hupper : (N : ℝ) ≤ (2 : ℝ) ^ (L N + 1) := by
    unfold L
    have hnat : N ≤ 2 ^ (Nat.log 2 N + 1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    exact_mod_cast hnat
  have hb := Real.log_le_log (by positivity) hlower
  have ht := Real.log_le_log hp hupper
  rw [Real.log_pow] at hb
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at ht
  refine ⟨Real.log_pos hn, hb, ?_⟩
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith only [ht, mul_le_mul_of_nonneg_right hl h₂.le]

private theorem square_window {a b x y w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) :
    (a * x / Real.sqrt w ≤ y ∧ y ≤ b * x / Real.sqrt w) ↔
    (a ^ 2 * x ^ 2 ≤ w * y ^ 2 ∧ w * y ^ 2 ≤ b ^ 2 * x ^ 2) := by
  have hs := Real.sqrt_pos.mpr hw
  have hys := mul_nonneg hy hs.le
  rw [div_le_iff₀ hs, le_div_iff₀ hs,
      ← sq_le_sq₀ (mul_nonneg ha hx) hys, ← sq_le_sq₀ hys (mul_nonneg hb hx)]
  have hsq : (y * Real.sqrt w) ^ 2 = w * y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw.le, mul_comm]
  rw [hsq, mul_pow, mul_pow]

private theorem real_of_int (h : IntTarget) : RealTarget := by
  obtain ⟨K, N₀, hK, h₀, hs⟩ := h
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < Real.log 2 / (K : ℝ) := div_pos h₂ hk
  have hb : 0 < 2 * (K : ℝ) * Real.log 2 := by positivity
  refine ⟨Real.sqrt (Real.log 2 / K), Real.sqrt (2 * (K : ℝ) * Real.log 2),
    Real.sqrt_pos.mpr ha, Real.sqrt_pos.mpr hb, N₀, h₀, ?_⟩
  intro N hN
  obtain ⟨hw, hlo, hhi⟩ := bracket_log (h₀.trans hN)
  obtain ⟨hleft, hright⟩ := hs N hN
  have he : (N : ℝ) ^ 2 ≤ (K : ℝ) * L N * (count N : ℝ) ^ 2 := by
    exact_mod_cast hleft
  have hf : (L N : ℝ) * (count N : ℝ) ^ 2 ≤ (K : ℝ) * (N : ℝ) ^ 2 := by
    exact_mod_cast hright
  rw [← count_eq_realCount]
  apply (square_window (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Nat.cast_nonneg N) (Nat.cast_nonneg (count N)) hw).mpr
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  constructor
  · calc
      Real.log 2 / K * (N : ℝ) ^ 2
          ≤ Real.log 2 / K * ((K : ℝ) * L N * (count N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left he ha.le
      _ = ((L N : ℝ) * Real.log 2) * (count N : ℝ) ^ 2 := by
            field_simp <;> ring
      _ ≤ Real.log N * (count N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
  · calc
      Real.log N * (count N : ℝ) ^ 2
          ≤ (2 * Real.log 2 * L N) * (count N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
      _ = (2 * Real.log 2) * ((L N : ℝ) * (count N : ℝ) ^ 2) := by ring
      _ ≤ (2 * Real.log 2) * ((K : ℝ) * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hf (by positivity)
      _ = 2 * (K : ℝ) * Real.log 2 * (N : ℝ) ^ 2 := by ring

private theorem int_of_real (h : RealTarget) : IntTarget := by
  obtain ⟨a, b, ha, hb, N₀, h₀, hs⟩ := h
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha₂ : 0 < a ^ 2 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt
    (max (1 : ℝ) (max (2 * Real.log 2 / a ^ 2) (b ^ 2 / Real.log 2)))
  obtain ⟨hk, hkl, hkr⟩ := (show (1 : ℝ) < K ∧
      2 * Real.log 2 / a ^ 2 < K ∧ b ^ 2 / Real.log 2 < K by
    simpa only [max_lt_iff] using hK)
  have hkn : 1 ≤ K := by exact_mod_cast hk.le
  have hka := (div_le_iff₀ ha₂).mp hkl.le
  have hkb := (div_le_iff₀ h₂).mp hkr.le
  refine ⟨K, N₀, hkn, h₀, ?_⟩
  intro N hN
  obtain ⟨hw, hlo, hhi⟩ := bracket_log (h₀.trans hN)
  have hr := hs N hN
  rw [← count_eq_realCount] at hr
  obtain ⟨hu, hv⟩ := (square_window ha.le hb.le (Nat.cast_nonneg N)
    (Nat.cast_nonneg (count N)) hw).mp hr
  constructor
  · have he : (N : ℝ) ^ 2 ≤ (K : ℝ) * L N * (count N : ℝ) ^ 2 := by
      apply (mul_le_mul_iff_right₀ ha₂).mp
      calc
        a ^ 2 * (N : ℝ) ^ 2 ≤ Real.log N * (count N : ℝ) ^ 2 := hu
        _ ≤ (2 * Real.log 2 * L N) * (count N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
        _ ≤ ((K : ℝ) * a ^ 2 * L N) * (count N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hka (Nat.cast_nonneg _)) (sq_nonneg _)
        _ = a ^ 2 * ((K : ℝ) * L N * (count N : ℝ) ^ 2) := by ring
    exact_mod_cast he
  · have hf : (L N : ℝ) * (count N : ℝ) ^ 2 ≤ (K : ℝ) * (N : ℝ) ^ 2 := by
      apply (mul_le_mul_iff_right₀ h₂).mp
      calc
        Real.log 2 * ((L N : ℝ) * (count N : ℝ) ^ 2)
            = ((L N : ℝ) * Real.log 2) * (count N : ℝ) ^ 2 := by ring
        _ ≤ Real.log N * (count N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
        _ ≤ b ^ 2 * (N : ℝ) ^ 2 := hv
        _ ≤ ((K : ℝ) * Real.log 2) * (N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hkb (sq_nonneg _)
        _ = Real.log 2 * ((K : ℝ) * (N : ℝ) ^ 2) := by ring
    exact_mod_cast hf

/-- Both asymptotic comparisons apply to the same set of qualifying starts. -/
theorem int_iff_real : IntTarget ↔ RealTarget :=
  ⟨real_of_int, int_of_real⟩

end CollatzNaturalClock
