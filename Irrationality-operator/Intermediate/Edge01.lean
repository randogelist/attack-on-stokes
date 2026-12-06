import Intermediate.Core
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! E01: independent integer-form soundness. -/
namespace IrrationalityOperator.Intermediate

theorem E01_integer_form_soundness (x : ℝ)
    (h : SmallIntegerForms x) : Irrational x := by
  rw [irrational_iff_ne_rational]
  intro a b hb hx
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hb2 : 0 < (b : ℝ)^2 := by positivity
  obtain ⟨p, q, hp, hs⟩ := h (1 / (b : ℝ)^2) (one_div_pos.mpr hb2)
  have heq : (b : ℝ) * x = (a : ℝ) := by
    rw [hx]
    field_simp [hbR] <;> ring
  have hcast : ((b * (q * a - p * b) : ℤ) : ℝ) =
      (b : ℝ)^2 * ((q : ℝ) * x - (p : ℝ)) := by
    simp only [Int.cast_mul, Int.cast_sub]
    rw [← heq]
    ring
  have hpR : 0 < ((b * (q * a - p * b) : ℤ) : ℝ) := by
    rw [hcast]
    exact mul_pos hb2 hp
  have hsR : ((b * (q * a - p * b) : ℤ) : ℝ) < 1 := by
    rw [hcast]
    simpa only [mul_comm] using (lt_div_iff₀ hb2).mp hs
  have hpZ : 0 < b * (q * a - p * b) := by exact_mod_cast hpR
  have hsZ : b * (q * a - p * b) < 1 := by exact_mod_cast hsR
  omega

end IrrationalityOperator.Intermediate
