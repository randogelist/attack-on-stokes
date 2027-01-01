/- Adapted from Level.Descent.Density.Support by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Paths

/-! The supports of the finite pullbacks. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide

def span (t : ℕ) := 2 ^ t * (2 * scale)

theorem span_mono : Monotone span :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem span_step (t : ℕ) : span (t + 1) = 2 * span t := by
  rw [span, span, pow_succ', mul_assoc]

theorem span_triple (t : ℕ) : ∃ a, span t = 3 * a := by
  refine ⟨2 ^ t * (2 * (1024 * 3 ^ 116999)), ?_⟩
  unfold span scale
  rw [show (117000 : ℕ) = 116999 + 1 from rfl, pow_succ', mul_left_comm 1024 3,
    mul_left_comm 2 3, mul_left_comm (2 ^ t) 3]

theorem span_max : span 2340000 ≤ 2 ^ 2600000 := by
  unfold span scale
  have hp : 3 ^ 117000 ≤ (2 : ℕ) ^ (2 * 117000) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hp)))
  rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add, ← pow_succ', ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem step_lo (x : ℕ) : x ≤ 2 * tmap x := by unfold tmap; split <;> omega
theorem step_hi (x : ℕ) : tmap x ≤ 2 * x := by unfold tmap; split <;> omega

theorem reach_lo (x t : ℕ) : x ≤ 2 ^ t * advance x t := by
  have h := advance_lower x t
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans h

variable {t x k : ℕ} {F : ℕ → Prop}

theorem outside (h : span t ≤ x) : flow F t k x = 0 := by
  have hl : 2 * scale ≤ advance x t := Nat.le_of_mul_le_mul_left
    (h.trans (reach_lo x t)) (by positivity)
  have ha : scale ≤ advance x t := by omega
  have hb : scale ≤ tmap (advance x t) := by have := step_lo (advance x t); omega
  simp [flow, charge, mark, ha, hb]

theorem exhausted (h : 117000 ≤ k + oddCount x t) : flow F t k x = 0 := by
  simp [flow, charge, active, not_lt.mpr h]

theorem charge_bound (F : ℕ → Prop) (k x : ℕ) : |charge F k x| ≤ 2 / scale := by
  have hp : (0 : ℝ) < scale := Nat.cast_pos.mpr scale_pos
  unfold charge
  split
  · by_cases ha : scale ≤ x ∨ scale ≤ tmap x
    · have hh : scale ≤ 2 * x := by have := step_hi x; omega
      have he : (scale : ℝ) ≤ 2 * x := by exact_mod_cast hh
      have hm : |mark x - mark (tmap x)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [mark_cap x, mark_cap (tmap x), mark_nonneg x, mark_nonneg (tmap x)]
      have hx : (0 : ℝ) < x := by linarith
      rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx hp]
      exact (mul_le_mul_of_nonneg_right hm hp.le).trans (by linarith)
    · rw [mark, mark, ite_eq_right (show ¬scale ≤ x from fun h => ha (.inl h)),
        ite_eq_right (show ¬scale ≤ tmap x from fun h => ha (.inr h)), sub_zero, zero_div, abs_zero]
      positivity
  · rw [abs_zero]; positivity

end CollatzLocal.Descent
end
