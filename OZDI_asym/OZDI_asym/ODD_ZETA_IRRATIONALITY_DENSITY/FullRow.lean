import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.EvenRows
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The odd binomial row at unit scale

Dividing the rescaled row by two gives the difference of two shifted
p-series. The only surviving terms have denominators 1 and 2.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

private theorem full_row_rescale (c u : ℝ) (n : ℕ) :
    c * (1 / u ^ (n + 1)) =
      (c * (1 / 2 : ℝ) ^ n * (1 / (u / 2) ^ (n + 1))) / 2 := by
  have h : (1 / 2 : ℝ) ^ n * (1 / (u / 2) ^ (n + 1)) = 2 / u ^ (n + 1) := by
    rw [div_pow, div_pow, one_pow, one_div_div, pow_succ (2 : ℝ) n,
      ← mul_div_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero),
      one_mul]
  rw [mul_assoc c, h]
  ring

/-- The unit-scale row, indexed by the denominator i + 2 of the zeta tail. -/
theorem full_odd_row (k i : ℕ) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * k + 1) : ℝ) * (1 / ((i : ℝ) + 2) ^ (2 * j + 3)))
      ((1 / ((i : ℝ) + 1) ^ (2 * k + 2) - 1 / ((i : ℝ) + 3) ^ (2 * k + 2)) / 2) := by
  have hx : 1 ≤ ((i : ℝ) + 2) / 2 := by
    linarith [Nat.cast_nonneg i (α := ℝ)]
  have hs := (odd_row k (((i : ℝ) + 2) / 2) hx).div_const 2
  rw [show 2 * (((i : ℝ) + 2) / 2) - 1 = (i : ℝ) + 1 by ring,
      show 2 * (((i : ℝ) + 2) / 2) + 1 = (i : ℝ) + 3 by ring] at hs
  apply hs.congr_fun
  intro j
  exact full_row_rescale ((2 * j + 2).choose (2 * k + 1) : ℝ) ((i : ℝ) + 2) (2 * j + 2)

/-- Subtracting the tails starting at one and three leaves exactly two terms. -/
theorem full_odd_sites (k : ℕ) :
    HasSum (fun i : ℕ =>
      (1 / ((i : ℝ) + 1) ^ (2 * k + 2) - 1 / ((i : ℝ) + 3) ^ (2 * k + 2)) / 2)
      ((1 + 1 / (2 : ℝ) ^ (2 * k + 2)) / 2) := by
  let f (n : ℕ) := 1 / (n : ℝ) ^ (2 * k + 2)
  have hf : Summable f := (Real.summable_one_div_nat_pow (p := 2 * k + 2)).mpr (by omega)
  have h₁ := (hasSum_nat_add_iff' (f := f) 1).mpr hf.hasSum
  have h₃ := (hasSum_nat_add_iff' (f := f) 3).mpr hf.hasSum
  have hs := h₁.sub h₃
  have hprefix : (∑ n ∈ Finset.range 3, f n) =
      (∑ n ∈ Finset.range 1, f n) + 1 + 1 / (2 : ℝ) ^ (2 * k + 2) := by
    calc
      _ = (∑ n ∈ Finset.range 2, f n) + f 2 := Finset.sum_range_succ f 2
      _ = (∑ n ∈ Finset.range 1, f n) + f 1 + f 2 :=
        congrArg (fun a : ℝ => a + f 2) (Finset.sum_range_succ f 1)
      _ = _ := by simp [f]
  have hcancel (a b c : ℝ) : a - b - (a - (b + 1 + c)) = 1 + c := by ring
  rw [hprefix, hcancel] at hs
  simpa only [f, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hs.div_const 2

#print axioms full_odd_row
#print axioms full_odd_sites

end Secondgen.Admission.Anchored

end
