import AttackOnTPC.RHTPC.Spine.Crossing
import AttackOnTPC.RHTPC.Spine.LogSignal
import Mathlib.NumberTheory.Chebyshev

/-!
For the one-sided error at scale m^(3/2), it suffices to control U at the
predictor crossings. Chebyshev's upper bound puts a(π(m)) below 4m
eventually, so passing to this subsequence costs at most a factor of eight.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

private theorem shortcut_primeCount (n : ℕ) : primeCount n = Nat.primeCounting n := by
  rw [primeCount, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le h.1.2, h.2⟩,
    fun h => ⟨⟨h.2.two_le, Nat.le_of_lt_succ h.1⟩, h.2⟩⟩

private theorem shortcut_predictor_lower {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 1) / Real.log n ≤ C n := by
  refine le_trans ?_ (logCount_le_C n)
  unfold logCount
  calc
    _ = ∑ _i ∈ Finset.Icc 2 n, (Real.log n)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.cast_sub (show 2 ≤ n + 1 by omega), Nat.cast_succ, Nat.cast_two, div_eq_mul_inv]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨h₂, hin⟩ := Finset.mem_Icc.mp hi
      have hp : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
      exact inv_anti₀ (Real.log_pos hp) (Real.log_le_log (zero_lt_one.trans hp)
        (Nat.cast_le.mpr hin))

theorem rank_crossing_linear :
    ∀ᶠ m : ℕ in atTop, a (primeCount m) ≤ 4 * m := by
  have he : 0 < 2 - Real.log 4 := by
    have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_two]
    linarith only [hl]
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le he),
    eventually_ge_atTop (16 : ℕ)] with m hπ hm
  change (Nat.primeCounting ⌊(m : ℝ)⌋₊ : ℝ) ≤
    (Real.log 4 + (2 - Real.log 4)) * (m : ℝ) / Real.log m at hπ
  rw [Nat.floor_natCast, ← shortcut_primeCount,
    show Real.log 4 + (2 - Real.log 4) = 2 by ring] at hπ
  have hb : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith only [hb]
  have hm1 : 1 < (m : ℝ) := by linarith only [hb]
  have hl := Real.log_pos hm1
  have h4 : 2 * Real.log 4 ≤ Real.log m := by
    have hh := Real.log_le_log (by norm_num : 0 < (4 : ℝ)^2)
      (show (4 : ℝ)^2 ≤ m by linarith only [hb])
    rwa [Real.log_pow, Nat.cast_two] at hh
  have hn : 2 ≤ 4 * m := by omega
  apply a_min hn
  refine hπ.trans (le_trans ?_ (shortcut_predictor_lower hn))
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine (div_le_div_iff₀ hl (Real.log_pos (by linarith only [hb]))).mpr ?_
  rw [Real.log_mul (by norm_num) hm0.ne']
  linarith only [mul_le_mul_of_nonneg_left h4 hm0.le,
    mul_le_mul_of_nonneg_right hm1.le hl.le]

/-- Short transfer through the exact inverse, with no error term in the rank. -/
theorem rank_small_of_U_small
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, -(ε * (n : ℝ) * Real.sqrt n) ≤ U n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      -(ε * (m : ℝ) * Real.sqrt m) ≤ D (primeCount m) := by
  intro ε hε
  have hp : Tendsto primeCount atTop atTop := by
    rw [show primeCount = Nat.primeCounting from funext shortcut_primeCount]
    exact Nat.tendsto_primeCounting
  filter_upwards [rank_crossing_linear, hp.eventually floor_C_a,
    hp.eventually (a_tendsto.eventually (hu (ε / 8) (by positivity)))] with m hm hc hu'
  have hd := U_le_D (a (primeCount m))
  rw [hc] at hd
  refine le_trans (neg_le_neg ?_) (hu'.trans hd)
  have ha : (a (primeCount m) : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hm
  have hs : Real.sqrt (a (primeCount m) : ℝ) ≤ 2 * Real.sqrt m := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [ha]
  calc
    _ ≤ ε / 8 * (4 * (m : ℝ)) * (2 * Real.sqrt m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hs
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end AttackOnTPC.RHTPC
