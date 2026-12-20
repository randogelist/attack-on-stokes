import RHRedWeakPNT.Spine.StripBound

/-! One radius works for the entire character family and the full height range.
Write L = log x. The initial sum stops at N = floor((L^(A+B+1))^4).
In particular log(N+1) is only O(log L). -/

namespace RHRedWeakPNT
open Filter Real

private theorem scale_small (C : ℝ) (hC : 0 < C) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, (C * log L) ^ m ≤ L := by
  have ht := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < (C ^ m)⁻¹ by positivity)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with L h hL
  have hp := log_nonneg hL
  have hL0 := zero_le_one.trans hL
  rw [mul_pow, mul_comm, ← le_div_iff₀ (pow_pos hC m)]
  simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hp m),
    Real.norm_of_nonneg hL0, div_eq_inv_mul] using h

private theorem head_cutoff (L : ℝ) (hL : 8 ≤ L) (a : ℕ) :
    ∃ N : ℕ, 0 < N ∧ L ^ a ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ∧
      log ((N : ℝ) + 1) ≤ ((a * 4 + 1 : ℕ) : ℝ) * log L := by
  have h1 : 1 ≤ L := by linarith
  have h0 := zero_le_one.trans h1
  let Y := (L ^ a) ^ 4
  have hY : 1 ≤ Y := one_le_pow₀ (one_le_pow₀ h1)
  have hlo : Y ≤ (⌊Y⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one Y).le
  have hhi : (⌊Y⌋₊ : ℝ) + 1 ≤ L ^ (a * 4 + 1) := by
    rw [pow_succ, pow_mul]
    change (⌊Y⌋₊ : ℝ) + 1 ≤ Y * L
    have hmul := mul_le_mul_of_nonneg_left (show 2 ≤ L by linarith) (zero_le_one.trans hY)
    linarith only [hmul, hY, Nat.floor_le (zero_le_one.trans hY)]
  refine ⟨⌊Y⌋₊, Nat.floor_pos.mpr hY, ?_, ?_⟩
  · have hh := Real.rpow_le_rpow (zero_le_one.trans hY) hlo (show (0:ℝ) ≤ 1 / 4 by norm_num)
    unfold Y at hh
    rw [← Real.rpow_natCast_mul (pow_nonneg h0 a) 4 (1 / 4),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hh
    exact hh
  · rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

/-- Subpower growth on the enlarged thin strip. B is the height exponent.
The same R controls all moduli including the square characters. -/
theorem strip (A B J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∃ R : ℝ, 16 ≤ R ∧ (J.factorial : ℝ) ≤ R ∧
      R ^ (18 + 16 * J) ≤ L ∧
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L ^ A →
      ∀ ξ : DirichletCharacter ℂ q, ξ ≠ 1 → ∀ s : ℂ,
        |s.re - 1| ≤ 4 / R → |s.im| ≤ 2 * L ^ B + 2 → ‖ξ.LFunction s‖ ≤ R := by
  let m : ℝ := (((A + B + 1) * 4 + 1 : ℕ) : ℝ)
  let C := (J.factorial : ℝ) + 16 + 4 * m + Real.exp 1 * (1 + m) + 6
  have hm : 0 ≤ m := by unfold m; positivity
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [scale_small C hC (18 + 16 * J), eventually_ge_atTop (8 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with L hc hL hl
  let R := C * log L
  have h1 : 1 ≤ L := by linarith
  have h0 := zero_le_one.trans h1
  have hterm : 0 ≤ Real.exp 1 * (1 + m) := by positivity
  have hfac : 0 ≤ (J.factorial : ℝ) := Nat.cast_nonneg _
  have hCR : C ≤ R := le_mul_of_one_le_right hC.le hl
  have hr : 16 ≤ R := le_trans (show 16 ≤ C by unfold C; linarith) hCR
  have hR : 0 < R := by linarith
  have h4 : 4 * m ≤ C := by unfold C; linarith
  have h6 : Real.exp 1 * (1 + m) + 6 ≤ C := by unfold C; linarith
  refine ⟨R, hr, le_trans (show (J.factorial : ℝ) ≤ C by unfold C; linarith) hCR,
    hc, ?_⟩
  intro q _ hq ξ hξ s hσ ht
  obtain ⟨N, hN, hp, hn⟩ := head_cutoff L hL (A + B + 1)
  change log ((N : ℝ) + 1) ≤ m * log L at hn
  have hn0 := Real.log_nonneg (show 1 ≤ (N : ℝ) + 1 by simp)
  have hsmall : 4 / R ≤ (1 : ℝ) / 4 := (div_le_iff₀ hR).mpr (by linarith)
  have hs : 1 / 2 < s.re := by linarith [(abs_le.mp hσ).1]
  have hlog : log ((N : ℝ) + 1) * (1 - s.re) ≤ 1 := by
    calc
      _ ≤ log ((N : ℝ) + 1) * (4 / R) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hσ).1]) hn0
      _ ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hR]
        calc
          _ ≤ 4 * m * log L := by linarith
          _ ≤ R := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hl)
  have hB : 1 ≤ L ^ B := one_le_pow₀ h1
  have hnorm : 1 + ‖s‖ ≤ L ^ B * L := by
    have hr' : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hσ).2]⟩
    have hmul := mul_le_mul_of_nonneg_left hL (zero_le_one.trans hB)
    linarith only [Complex.norm_le_abs_re_add_abs_im s, hr', ht, hB, hmul]
  have hbig : (q : ℝ) * (1 + ‖s‖) ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    refine le_trans ?_ hp
    rw [pow_succ, pow_add, mul_assoc]
    exact mul_le_mul hq hnorm (by positivity) (pow_nonneg h0 A)
  refine (strip_bound ξ hξ N s hs hN hlog hbig).trans ?_
  calc
    _ ≤ Real.exp 1 * ((1 + m) * log L) + 6 * log L :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (by linarith)
    _ = (Real.exp 1 * (1 + m) + 6) * log L := by ring
    _ ≤ R := mul_le_mul_of_nonneg_right h6 (zero_le_one.trans hl)

end RHRedWeakPNT
