import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Positivity

/-!
# Reciprocal mass of the discarded prime powers

For each rational prime p and exponent k ≥ 2, the arithmetic input gives
at most d slots. Bounding by all integer bases ≥ 2 also covers repeated
norms at different places of the same field.
-/

set_option autoImplicit false

namespace GL2Mismatch

private theorem reciprocal_power_le (n k : ℕ) :
    1 / (((n + 2) ^ (k + 2) : ℕ) : ℝ) ≤
      1 / ((n + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k := by
  have h₂ : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [Nat.cast_pow, pow_add, div_pow, one_pow, div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ k) (sq_nonneg _)

private theorem summable_majorant (d : ℕ) :
    Summable (fun j : (ℕ × ℕ) × Fin d =>
      1 / ((j.1.1 + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ j.1.2) := by
  have hp : Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ) ^ 2) 2).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  have hpk := hp.mul_of_nonneg summable_geometric_two
    (fun n => show (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 by positivity)
    (fun k => show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity)
  have hd : Summable (fun _ : Fin d => (1 : ℝ)) := (hasSum_fintype _).summable
  have h := hpk.mul_of_nonneg hd
    (fun j => show (0 : ℝ) ≤
      1 / ((j.1 + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j.2 by positivity)
    (fun _ => zero_le_one)
  simpa only [mul_one] using h

/-- The coding records the base minus two, the exponent minus two,
and the place within the bounded fiber. -/
theorem summable_bad_of_coding {ι : Type*} (N : ι → ℕ) (B : ι → Prop) [DecidablePred B]
    (h : ∃ d : ℕ, ∃ e : {i // B i} ↪ (ℕ × ℕ) × Fin d,
      ∀ i, N i.val = ((e i).1.1 + 2) ^ ((e i).1.2 + 2)) :
    Summable (fun i => if B i then 1 / (N i : ℝ) else 0) := by
  obtain ⟨d, e, hN⟩ := h
  have hi : Function.Injective (fun i : {i // B i} => i.val) :=
    fun _ _ he => Subtype.ext he
  have hz : ∀ i ∉ Set.range (fun j : {i // B i} => j.val),
      (if B i then 1 / (N i : ℝ) else 0) = 0 := by
    intro i hnot
    exact if_neg (fun hi' => hnot ⟨⟨i, hi'⟩, rfl⟩)
  refine (hi.summable_iff (f := fun i => if B i then 1 / (N i : ℝ) else 0) hz).mp ?_
  refine ((summable_majorant d).comp_injective e.injective).of_nonneg_of_le ?_ ?_
  · intro i
    simp only [Function.comp_apply, if_pos i.property]
    positivity
  · intro i
    simp only [Function.comp_apply, if_pos i.property, hN i]
    exact reciprocal_power_le _ _

end GL2Mismatch
