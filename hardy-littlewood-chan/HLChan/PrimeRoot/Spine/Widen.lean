import HLChan.PrimeRoot.Spine.ScoreTransfer
import HLChan.PrimeRoot.Spine.IdealExtend

/-!
Enlarge the range of fixed-center estimates. Only widths above t² need
the block decomposition, so the extra 33 t² costs a bounded width ratio.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Filter
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

private theorem widen_budget (k : ℕ) {ε : ℝ} (he : 0 < ε) {t u B W : ℕ}
    (hu : u ≤ 7 * t) (hw : W ≤ 34 * B) :
    sparseBudget k u W ε ≤
      ((49 : ℝ) ^ (1 + ε) * 34 ^ k) * sparseBudget k t B ε := by
  have ht : (u : ℝ) ≤ 7 * (t : ℝ) := by exact_mod_cast hu
  have hb : (W : ℝ) ≤ 34 * (B : ℝ) := by exact_mod_cast hw
  have hs : (u : ℝ) ^ 2 ≤ 49 * (t : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2).trans_eq (by ring)
  unfold sparseBudget
  calc
    _ ≤ (49 * (t : ℝ) ^ 2) ^ (1 + ε) * (34 * (B : ℝ)) ^ k :=
      mul_le_mul (Real.rpow_le_rpow (sq_nonneg _) hs (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hb k) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 49) (sq_nonneg (t : ℝ)),
        mul_pow (34 : ℝ) (B : ℝ) k]
      ring

theorem widen_fixed {k : ℕ} (h : FixedAt k 4) : FixedAt k 16 := by
  intro ε he
  obtain ⟨C, hC, hc⟩ := h ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  let A := (49 : ℝ) ^ (1 + ε) * 34 ^ k
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C + 16 * (C * A), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with t hn ht
  intro B hb hbt
  have hp := sparse_budget_nonneg k t B ε
  by_cases hs : B ≤ t ^ 2
  · exact (hN t hn B hb (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp)
  let W := B + 33 * t ^ 2
  have hw : W ≤ 34 * B := by unfold W; omega
  have hw' : W ≤ 49 * t ^ 2 := by unfold W; omega
  have hu (u : ℕ) (hlo : 4 * t ≤ u) (hhi : u ≤ 7 * t) :
      familyMass k W (idealScore u) ((u : ℝ) ^ 2) ≤ (C * A) * sparseBudget k t B ε := by
    have hwidth : W ≤ 4 * u ^ 2 := by
      calc
        W ≤ 49 * t ^ 2 := hw'
        _ ≤ 64 * t ^ 2 := Nat.mul_le_mul_right _ (by decide : 49 ≤ 64)
        _ = 4 * (4 * t) ^ 2 := by ring
        _ ≤ 4 * u ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hlo 2)
    refine (hN u (by omega) W (by unfold W; omega) hwidth).trans ?_
    rw [mul_assoc C A]
    exact mul_le_mul_of_nonneg_left (widen_budget k he hhi hw) hC.le
  refine (ideal_extend_mass k t B ht).trans ?_
  calc
    _ ≤ 4 * ((C * A) * sparseBudget k t B ε + 3 * ((C * A) * sparseBudget k t B ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hu (7 * t) (by omega) le_rfl)
        (mul_le_mul_of_nonneg_left (hu (4 * t) le_rfl (by omega)) (by norm_num))) (by norm_num)
    _ = 16 * (C * A) * sparseBudget k t B ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hp

end MasterPackage.HardyLittlewood.PrimeRoot
