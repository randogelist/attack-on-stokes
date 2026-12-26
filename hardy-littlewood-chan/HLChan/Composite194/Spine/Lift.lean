import HLChan.Composite194.Spine.Widths
import HLChan.Composite194.Spine.Length

/-!
Square lengths and dyadic widths suffice for the original mean square.
This argument uses neither the arithmetic estimate nor the signed comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

theorem grid_to_dyadic {k : ℕ} (hk : 2 ≤ k) (h : GridAt k squareRaw) :
    DyadicAt k := by
  intro ε he
  obtain ⟨C, hC, n, hg⟩ := h ε he
  obtain ⟨D, hD, hl⟩ := length_control k hk ε he
  refine ⟨2 * C * (4 : ℝ) ^ (1 + ε) + D, by positivity, ?_⟩
  filter_upwards [hl, eventually_ge_atTop ((n + 2) ^ 2)] with x hx hx'
  intro B hB hBx hd
  obtain ⟨hxY, hY⟩ := root_spec x (hB.trans hBx)
  have hn : n + 2 ≤ upperRoot x := by
    by_contra! hlt
    exact (not_lt_of_ge (hx'.trans hxY))
      (pow_lt_pow_left₀ hlt (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0))
  have hs := hg (upperRoot x) (by omega) (by omega) B hB (hBx.trans hxY) hd
  unfold squareRaw at hs
  rw [raw_mass] at hs
  have hY' : (upperRoot x : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by exact_mod_cast hY
  have hp := Real.rpow_le_rpow (sq_nonneg _) hY' (by positivity : 0 ≤ 1 + ε)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg x)] at hp
  have hbound := hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hC.le) (pow_nonneg (show 0 ≤ (B : ℝ) by positivity) k))
  linarith only [hx B hB hBx, hbound]

theorem chan_to_grid {k : ℕ} (h : ChanAt k) : GridAt k squareRaw := by
  intro ε he
  obtain ⟨C, hC, ha⟩ := h ε he
  obtain ⟨n, hn⟩ := eventually_atTop.1 ha
  refine ⟨C, hC, n, ?_⟩
  intro t hnt ht B hB hBt _
  have hn' : n ≤ t ^ 2 := hnt.trans (by nlinarith)
  have hs := hn (t ^ 2) hn' B hB hBt
  rw [Nat.cast_pow] at hs
  exact hs

theorem grid_iff_chan {k : ℕ} (hk : 2 ≤ k) : GridAt k squareRaw ↔ ChanAt k :=
  ⟨fun h => dyadic_to_chan (grid_to_dyadic hk h), chan_to_grid⟩

theorem chan_iff_grid : CX_CHAN_MS ↔ ∀ k : ℕ, 2 ≤ k → GridAt k squareRaw :=
  ⟨fun h k hk => chan_to_grid (h k hk), fun h k hk => (grid_iff_chan hk).mp (h k hk)⟩

end MasterPackage.HardyLittlewood.Composite194
