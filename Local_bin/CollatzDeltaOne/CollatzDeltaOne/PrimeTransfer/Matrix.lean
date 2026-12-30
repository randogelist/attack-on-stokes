import Mathlib

/-! Exact finite identities for one column of a binary matrix.
The two samples in the disagreement formula are drawn with replacement. -/

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer

open Finset
set_option autoImplicit false

def avg (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / (s.card : ℝ)

theorem avg_const {s : Finset ℕ} (hs : s.Nonempty) (x : ℝ) :
    avg s (fun _ => x) = x := by
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  unfold avg
  rw [sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]

theorem avg_mul_sub (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) (hs : s.Nonempty) :
    avg s (fun i => f i - c) = avg s f - c := by
  calc
    _ = avg s f - avg s (fun _ => c) := by
      unfold avg
      rw [sum_sub_distrib, sub_div]
    _ = _ := by rw [avg_const hs]

private theorem matrix_affine {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ)
    (a b : ℝ) : avg s (fun i => a + b * f i) = a + b * avg s f := by
  calc
    _ = avg s (fun _ => a) + b * avg s f := by
      unfold avg
      rw [sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    _ = _ := by rw [avg_const hs]

theorem avg_bounds {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : 0 ≤ avg s f ∧ avg s f ≤ 1 := by
  have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  constructor
  · unfold avg
    refine div_nonneg (sum_nonneg ?_) hc
    intro i _
    rcases hf i with hi | hi <;> norm_num [hi]
  · calc
      avg s f ≤ avg s (fun _ => 1) := by
        unfold avg
        refine div_le_div_of_nonneg_right (sum_le_sum ?_) hc
        intro i _
        rcases hf i with hi | hi <;> norm_num [hi]
      _ = 1 := avg_const hs 1

/-- Mean disagreement with a fixed binary reference. -/
theorem ref_formula {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (r : ℝ) (hr : r = 0 ∨ r = 1) :
    avg s (fun i => |f i - r|) = avg s f + (1 - 2 * avg s f) * r := by
  have he : (fun i => |f i - r|) = (fun i => r + (1 - 2 * r) * f i) := by
    funext i
    rcases hf i with hi | hi <;> rcases hr with hr' | hr' <;> norm_num [hi, hr']
  rw [he, matrix_affine hs f]
  ring

/-- Mean disagreement of two independent uniform samples from the column. -/
theorem pair_formula {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) :
    avg s (fun i => avg s (fun j => |f i - f j|)) =
      2 * avg s f * (1 - avg s f) := by
  have hrow : (fun i => avg s (fun j => |f i - f j|)) =
      (fun i => avg s f + (1 - 2 * avg s f) * f i) := by
    funext i
    refine Eq.trans ?_ (ref_formula hs f hf (f i) (hf i))
    exact congrArg (avg s) (funext fun j => abs_sub_comm (f i) (f j))
  rw [hrow, matrix_affine hs f]
  ring

end CollatzDeltaOne.PrimeTransfer
end
