import HLChan.Composite194.Spine.Comparison

/-!
The wide dyadic boxes satisfy t² ≤ 4B. Setting the other rows to zero
allows both wide hypotheses to use the same grid estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def wideGrid (u : ArrayRow) (t B : ℕ) : Row :=
  if t ^ 2 ≤ 4 * B then u t B else fun _ => 0

private theorem zero_row_mass (B : ℕ) : mass 2 B (fun _ => 0) = 0 := by
  simp [mass]

theorem wideGrid_bound {u : ArrayRow} (h : GridAt 2 u) : GridAt 2 (wideGrid u) := by
  intro ε he
  obtain ⟨C, hC, n, hu⟩ := h ε he
  refine ⟨C, hC, n, ?_⟩
  intro t hn ht B hB hb hd
  by_cases hw : t ^ 2 ≤ 4 * B
  · rw [wideGrid, if_pos hw]
    exact hu t hn ht B hB hb hd
  · rw [wideGrid, if_neg hw, zero_row_mass]
    positivity

theorem widePairs_iff_grid : WidePairs ↔ GridAt 2 (wideGrid squareRaw) := by
  constructor
  · intro h ε he
    obtain ⟨C, hC, hu⟩ := h ε he
    obtain ⟨n, hn⟩ := eventually_atTop.1 hu
    refine ⟨16 * C, by positivity, n, ?_⟩
    intro t ht ht' B _ hl _
    by_cases hr : t ^ 2 ≤ 4 * B
    · rw [wideGrid, if_pos hr, squareRaw, raw_mass]
      have ht2 : t ≤ t ^ 2 := by nlinarith
      have hub := (moment_mono 2 (t ^ 2) hl).trans (hn (t ^ 2) (ht.trans ht2))
      rw [Nat.cast_pow] at hub
      have hr' : (t : ℝ) ^ 2 ≤ 4 * (B : ℝ) := by exact_mod_cast hr
      exact hub.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) hr' 2) (by positivity :
          0 ≤ C * ((t : ℝ) ^ 2) ^ (1 + ε))).trans_eq (by ring))
    · rw [wideGrid, if_neg hr, zero_row_mass]
      positivity
  · intro h
    apply wide_of_seed
    intro ε he
    obtain ⟨C, hC, n, hu⟩ := h ε he
    refine ⟨C, hC, n, ?_⟩
    intro t ht ht'
    have ht4 : 4 ≤ t ^ 2 := by nlinarith
    let a := (t ^ 2 + 3) / 4
    have ha : 1 ≤ a := by unfold a; omega
    obtain ⟨hw, hw', hd⟩ := width_spec a ha
    have ha' : t ^ 2 ≤ 4 * a := by unfold a; omega
    have hh : 2 * a ≤ t ^ 2 := by unfold a; omega
    have hl := hw'.trans hh
    have hr : t ^ 2 ≤ 4 * upperWidth a := by omega
    refine ⟨upperWidth a, ha.trans hw, hl, hd, hr, ?_⟩
    have hm := hu t ht ht' (upperWidth a) (ha.trans hw) hl hd
    rw [wideGrid, if_pos hr, squareRaw, raw_mass] at hm
    exact hm

private def wideNumerator (t B : ℕ) : ℕ :=
  if t ^ 2 ≤ 4 * B then numerator 2 t B else 0

private theorem wide194_iff_integer :
    Wide194 ↔ IntegerBound wideNumerator (denominator 2) := by
  constructor
  · intro h j hj
    obtain ⟨n, hn⟩ := h j hj
    refine ⟨n, ?_⟩
    intro t ht ht' B hB hb hd
    by_cases hw : t ^ 2 ≤ 4 * B
    · rw [wideNumerator, if_pos hw]
      exact hn t ht ht' B hB hb hd hw
    · rw [wideNumerator, if_neg hw, zero_pow (show j ≠ 0 by omega)]
      exact Nat.zero_le _
  · intro h j hj
    obtain ⟨n, hn⟩ := h j hj
    refine ⟨n, ?_⟩
    intro t ht ht' B hB hb hd hw
    have hu := hn t ht ht' B hB hb hd
    rw [wideNumerator, if_pos hw] at hu
    exact hu

theorem wide194_iff_grid : Wide194 ↔ GridAt 2 (wideGrid (sample 2)) := by
  rw [wide194_iff_integer, integerBound_iff _ _ (denominator_pos 2)]
  have hg := pow_pos (gain_pos 2) 2
  constructor
  · intro h ε he
    obtain ⟨C, hC, n, hu⟩ := h ε he
    refine ⟨gain 2 ^ 2 * C, mul_pos hg hC, n, ?_⟩
    intro t hn ht B hB hb hd
    by_cases hw : t ^ 2 ≤ 4 * B
    · rw [wideGrid, if_pos hw]
      have hf := hu t hn ht B hB hb hd
      rw [wideNumerator, if_pos hw] at hf
      exact (sample_ineq le_rfl ht hB C ε).mpr hf
    · rw [wideGrid, if_neg hw, zero_row_mass]
      positivity
  · intro h ε he
    obtain ⟨C, hC, n, hu⟩ := h ε he
    refine ⟨C / gain 2 ^ 2, div_pos hC hg, n, ?_⟩
    intro t hn ht B hB hb hd
    by_cases hw : t ^ 2 ≤ 4 * B
    · rw [wideNumerator, if_pos hw]
      apply (sample_ineq le_rfl ht hB (C / gain 2 ^ 2) ε).mp
      rw [mul_div_cancel₀ _ hg.ne']
      have hf := hu t hn ht B hB hb hd
      rw [wideGrid, if_pos hw] at hf
      exact hf
    · rw [wideNumerator, if_neg hw, Nat.cast_zero, zero_div]
      positivity

end MasterPackage.HardyLittlewood.Composite194
