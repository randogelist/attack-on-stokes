import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BX06. Interpolation with a factorial bound

The point at index `j` is the point numbered `j + 1` in the ordered list.
All estimates include the empty list.
-/

noncomputable section

namespace OddZetaTwoThirds.Interpolation

open Finset

/-- Evaluation of the even interpolation product at `y`, normalized at `y₀`. -/
def P (J : ℕ) (u : ℕ → ℝ) (y₀ y : ℝ) : ℝ :=
  ∏ j ∈ range J, (y ^ 2 - u j ^ 2) / (y₀ ^ 2 - u j ^ 2)

theorem P_neg (J : ℕ) (u : ℕ → ℝ) (y₀ y : ℝ) :
    P J u y₀ (-y) = P J u y₀ y := by
  simp [P]

theorem P_self {J : ℕ} {u : ℕ → ℝ} {y₀ : ℝ}
    (h : ∀ j < J, y₀ ^ 2 ≠ u j ^ 2) : P J u y₀ y₀ = 1 := by
  unfold P
  exact prod_eq_one fun j hj => div_self (sub_ne_zero.mpr (h j (mem_range.mp hj)))

theorem P_node {J j : ℕ} (u : ℕ → ℝ) (y₀ : ℝ) (hj : j < J) :
    P J u y₀ (u j) = 0 := by
  unfold P
  exact prod_eq_zero (mem_range.mpr hj) (by simp)

private theorem product_over_indices (A : ℝ) (J : ℕ) :
    (∏ j ∈ range J, A / ((j : ℝ) + 1)) = A ^ J / (J.factorial : ℝ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [prod_range_succ, ih, div_mul_div_comm, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (J.factorial : ℝ)]

private theorem factor_bound {A D r n v k : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hv : 0 ≤ v) (hk : 0 < k)
    (hA : |A| ≤ n ^ 2 * v) (hD : 20 * n * k / (16 * r) ^ 2 ≤ |D|) :
    |A / D| ≤ 13 * r ^ 2 * n * v / k := by
  rw [abs_div]
  calc
    _ ≤ n ^ 2 * v / (20 * n * k / (16 * r) ^ 2) :=
      div_le_div₀ (by positivity) hA (by positivity) hD
    _ = (256 / 20) * (r ^ 2 * n * v / k) := by field_simp <;> ring
    _ ≤ 13 * (r ^ 2 * n * v / k) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- First inequality in [D]. The increasing distance from the first point
contributes all factors of the factorial in the denominator. -/
theorem factorial_bound {J : ℕ} {u : ℕ → ℝ} {y₀ y r n v : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hv : 0 ≤ v)
    (hnum : ∀ j < J, |y ^ 2 - u j ^ 2| ≤ n ^ 2 * v)
    (hgap : ∀ j < J, 20 * n * ((j : ℝ) + 1) / (16 * r) ^ 2 ≤ u j ^ 2 - y₀ ^ 2) :
    |P J u y₀ y| ≤ (13 * r ^ 2 * n * v) ^ J / (J.factorial : ℝ) := by
  rw [P, abs_prod, ← product_over_indices]
  refine prod_le_prod (fun j _ => abs_nonneg _) ?_
  intro j hj
  refine factor_bound hr hn hv (by positivity) (hnum j (mem_range.mp hj)) ?_
  rw [abs_sub_comm]
  exact (hgap j (mem_range.mp hj)).trans (le_abs_self _)

/-- Second inequality in [D]. The exponential series absorbs the factorial. -/
theorem factorial_to_exp {r n v δ E : ℝ} (J : ℕ)
    (hr : 0 < r) (hn : 0 < n) (hv : 0 ≤ v) (hδ : 0 < δ)
    (hE : E = r ^ 2 * n * δ) :
    (13 * r ^ 2 * n * v) ^ J / (J.factorial : ℝ) ≤
      Real.exp (13 * E) * (v / δ) ^ J := by
  have hscale : 13 * r ^ 2 * n * v = (13 * E) * (v / δ) := by
    rw [hE]
    field_simp <;> ring
  have hpos : 0 ≤ 13 * E := by rw [hE]; positivity
  calc
    _ = (13 * E) ^ J / (J.factorial : ℝ) * (v / δ) ^ J := by
      rw [hscale, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp (x := 13 * E) hpos J) (by positivity)

/-- Bound [D] at a normalized point `z`. The two geometric inputs are the
distance to each succeeding node and the upper endpoint of the short interval. -/
theorem exp_bound_of_spacing {J : ℕ} {u : ℕ → ℝ} {r n δ E a z : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hδ : 0 < δ) (hE : E = r ^ 2 * n * δ)
    (ha : 10 ≤ a) (hz : a + δ ≤ z)
    (hspace : ∀ j < J, ((j : ℝ) + 1) / (16 * r) ^ 2 ≤ u j - n * a)
    (hupper : ∀ j < J, u j ≤ n * (a + δ)) :
    |P J u (n * a) (n * z)| ≤ Real.exp (13 * E) * ((z ^ 2 - a ^ 2) / δ) ^ J := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hy₀ : 0 ≤ n * a := mul_nonneg hn.le ha₀
  have haz : a ≤ z := (le_add_of_nonneg_right hδ.le).trans hz
  have hv := sub_nonneg.mpr (pow_le_pow_left₀ ha₀ haz 2)
  have hu : ∀ j < J, n * a ≤ u j := by
    intro j hj
    exact sub_nonneg.mp (le_trans (by positivity) (hspace j hj))
  refine le_trans (factorial_bound hr hn hv ?_ ?_) (factorial_to_exp J hr hn hv hδ hE)
  · intro j hj
    have huy := (hupper j hj).trans (mul_le_mul_of_nonneg_left hz hn.le)
    have hsq := pow_le_pow_left₀ (hy₀.trans (hu j hj)) huy 2
    rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
    calc
      _ ≤ (n * z) ^ 2 - (n * a) ^ 2 :=
        sub_le_sub_left (pow_le_pow_left₀ hy₀ (hu j hj) 2) _
      _ = _ := by ring
  · intro j hj
    have hsum : 20 * n ≤ u j + n * a := by
      linarith only [hu j hj, mul_le_mul_of_nonneg_left ha hn.le]
    calc
      _ = 20 * n * (((j : ℝ) + 1) / (16 * r) ^ 2) := by ring
      _ ≤ (u j + n * a) * (u j - n * a) :=
        mul_le_mul hsum (hspace j hj) (by positivity) (le_trans (by positivity) hsum)
      _ = _ := by ring

end OddZetaTwoThirds.Interpolation

end
