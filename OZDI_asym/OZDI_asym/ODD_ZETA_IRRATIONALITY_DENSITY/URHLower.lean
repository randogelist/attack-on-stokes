import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A lower bound for the positive moments from the right endpoints of the gaps. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

private theorem lower_node_nonneg (n : ℕ) : 0 ≤ node n := by
  have hw : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  unfold node
  exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ hw))

private theorem lower_node_mono (n : ℕ) : node n ≤ node (n + 1) := by
  unfold node
  refine sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) _
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_succ]
  exact le_add_of_nonneg_right zero_le_one

private theorem lower_node_gap (n : ℕ) :
    node (n + 1) - node n ≤ 6 * (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 3) := by
  let w := (n : ℝ) + 1
  have hw : 1 ≤ w := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hw1 : 0 < w + 1 := by positivity
  simp only [node, Nat.cast_succ, sub_sub_sub_cancel_left]
  change 1 / w ^ 2 - 1 / (w + 1) ^ 2 ≤ 6 * (1 / (w + 1) ^ 3)
  field_simp
  nlinarith [sq_nonneg (w - 1)]

private theorem upper_power_increment (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ (k + 1) - x ^ (k + 1) ≤ ((k : ℝ) + 1) * (y ^ k * (y - x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := mul_le_mul_of_nonneg_left ih (hx.trans hxy)
    have hmono := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx hxy (k + 1)) (sub_nonneg.mpr hxy)
    simp only [Nat.cast_succ, pow_succ] at hrec hmono ⊢
    linear_combination hrec + hmono

private theorem lower_moment_step (k n : ℕ) :
    node (n + 1) ^ (k + 1) - node n ^ (k + 1) ≤
      (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 3 * node (n + 1) ^ k) * (6 * ((k : ℝ) + 1)) := by
  have hk : 0 ≤ (k : ℝ) + 1 := by positivity
  have hinc := upper_power_increment k (lower_node_nonneg n) (lower_node_mono n)
  have hscaled := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (lower_node_gap n) (pow_nonneg (lower_node_nonneg (n + 1)) k)) hk
  linear_combination hinc + hscaled

private theorem lower_node_limit : Tendsto node atTop (𝓝 1) := by
  change Tendsto (fun n => node n) atTop (𝓝 1)
  have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  unfold node
  simpa only [one_div_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hl

/-- Sum over the shifted moment terms, keeping the endpoint limit at one. -/
theorem moment_lower (k : ℕ) {a : ℝ}
    (h : HasSum (fun n : ℕ => (1 / ((n : ℝ) + 1) ^ 3) * node n ^ k) a) :
    1 / (6 * ((k : ℝ) + 1)) ≤ a := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 3 * node n ^ k
  have hs : HasSum f a := h
  have hf (n : ℕ) : 0 ≤ f n := by
    unfold f
    exact mul_nonneg (by positivity) (pow_nonneg (lower_node_nonneg n) k)
  have hlim : Tendsto (fun n => node n ^ (k + 1)) atTop (𝓝 1) := by
    simpa only [one_pow] using lower_node_limit.pow (k + 1)
  rw [div_le_iff₀ (by positivity : 0 < 6 * ((k : ℝ) + 1))]
  refine le_of_tendsto' hlim ?_
  intro N
  have hsum : (∑ n ∈ Finset.range (N + 1), f n) ≤ a :=
    (hs.summable.sum_le_tsum _ (fun n _ => hf n)).trans_eq hs.tsum_eq
  rw [Finset.sum_range_succ'] at hsum
  have hshift : (∑ n ∈ Finset.range N, f (n + 1)) ≤ a :=
    (le_add_of_nonneg_right (hf 0)).trans hsum
  calc
    node N ^ (k + 1) =
        ∑ n ∈ Finset.range N, (node (n + 1) ^ (k + 1) - node n ^ (k + 1)) := by
          rw [Finset.sum_range_sub (fun n => node n ^ (k + 1)), show node 0 = 0 by simp [node],
            zero_pow (Nat.succ_ne_zero k), sub_zero]
    _ ≤ ∑ n ∈ Finset.range N, f (n + 1) * (6 * ((k : ℝ) + 1)) :=
          Finset.sum_le_sum (fun n _ => lower_moment_step k n)
    _ ≤ a * (6 * ((k : ℝ) + 1)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hshift (by positivity)

end Secondgen.Admission.OddURH
