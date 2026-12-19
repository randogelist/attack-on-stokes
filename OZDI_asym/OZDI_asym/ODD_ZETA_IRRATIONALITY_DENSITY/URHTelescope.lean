import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A telescoping bound for the positive moments of the nodes 1 − 1/(n+1)². -/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem moment_node_nonneg (n : ℕ) : 0 ≤ node n := by
  have hw : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ hw))

private theorem moment_node_gap (n : ℕ) :
    1 / ((n : ℝ) + 1) ^ 3 ≤ 2 * (node (n + 1) - node n) := by
  let w := (n : ℝ) + 1
  have hw : 1 ≤ w := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hw1 : 0 < w + 1 := by positivity
  simp only [node, Nat.cast_succ, sub_sub_sub_cancel_left]
  change 1 / w ^ 3 ≤ 2 * (1 / w ^ 2 - 1 / (w + 1) ^ 2)
  field_simp
  nlinarith [sq_nonneg (w - 1)]

private theorem power_increment (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ((k : ℝ) + 1) * (x ^ k * (y - x)) ≤ y ^ (k + 1) - x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := mul_le_mul_of_nonneg_left ih hx
    have hmono := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx hxy (k + 1)) (sub_nonneg.mpr hxy)
    simp only [Nat.cast_succ, pow_succ] at hrec hmono ⊢
    linear_combination hrec + hmono

private theorem moment_step (k n : ℕ) :
    1 / ((n : ℝ) + 1) ^ 3 * node n ^ k ≤
      2 / ((k : ℝ) + 1) * (node (n + 1) ^ (k + 1) - node n ^ (k + 1)) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hx := moment_node_nonneg n
  have hgap := moment_node_gap n
  have hxy : node n ≤ node (n + 1) := by
    have hpos : 0 < 1 / ((n : ℝ) + 1) ^ 3 := by positivity
    linarith
  have hscaled := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hgap (pow_nonneg hx k)) hk.le
  have hinc := power_increment k hx hxy
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hk]
  linear_combination hscaled + 2 * hinc

/-- Sum the consecutive increments of the (k + 1)-st power of the nodes. -/
theorem moment_bound (k : ℕ) {a : ℝ}
    (h : HasSum (fun n : ℕ => (1 / ((n : ℝ) + 1) ^ 3) * node n ^ k) a) :
    a ≤ 2 / ((k : ℝ) + 1) := by
  refine le_of_tendsto' h.tendsto_sum_nat ?_
  intro N
  calc
    (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 3 * node n ^ k)
        ≤ ∑ n ∈ Finset.range N, 2 / ((k : ℝ) + 1) *
            (node (n + 1) ^ (k + 1) - node n ^ (k + 1)) :=
          Finset.sum_le_sum (fun n _ => moment_step k n)
    _ = 2 / ((k : ℝ) + 1) * (node N ^ (k + 1) - node 0 ^ (k + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun n => node n ^ (k + 1))]
    _ ≤ 2 / ((k : ℝ) + 1) := by
          have hN : node N ≤ 1 := sub_le_self _ (by positivity)
          exact mul_le_of_le_one_right (by positivity)
            ((sub_le_self _ (pow_nonneg (moment_node_nonneg 0) _)).trans
              (pow_le_one₀ (moment_node_nonneg N) hN))

end Secondgen.Admission.OddURH
