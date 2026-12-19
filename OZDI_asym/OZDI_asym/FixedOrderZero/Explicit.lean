import PreLean.Spine.Admission.PAHVRFiniteInput
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Explicit dyadic truncation for odd-zeta values

For m ≥ N, multiplying the order-zero term by N still leaves a bound
of 1/(m+1)². The same convergent majorant works for all odd arguments.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.FixedOrderZero

open Filter
open scoped Topology

private theorem reciprocal_squares : Summable point := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  unfold point
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

private theorem scaled_term (i : ℕ) {N m : ℕ} (hm : N ≤ m) :
    (N : ℝ) * ‖((GP.weight m * GP.feature i 0 m : ℝ) : ℂ)‖ ≤ point m := by
  let x : ℝ := (m : ℝ) + 1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hN : (N : ℝ) ≤ x :=
    (Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one)
  have hpos : 0 ≤ GP.weight m * GP.feature i 0 m := by
    simp only [GP.weight, GP.feature, pow_zero]
    positivity
  rw [Complex.norm_of_nonneg hpos]
  simp only [GP.weight, GP.feature, pow_zero]
  change (N : ℝ) * (1 / x ^ 3 * (1 / x ^ (2 * i))) ≤ 1 / x ^ 2
  calc
    _ ≤ x * (1 / x ^ 3 * 1) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left
        (div_le_self zero_le_one (one_le_pow₀ hx)) (by positivity)) (by positivity) hx0.le
    _ = _ := by
      rw [mul_one, ← mul_div_assoc, mul_one, pow_succ' x 2, ← div_div, div_self hx0.ne']

/-- The scaled truncation error is bounded uniformly in i. -/
theorem order_zero_tail (i N : ℕ) :
    (N : ℝ) * ‖ahvrJetPartial N (i, 0) - zetaJet (i, 0)‖ ≤
      (∑' m : ℕ, point m) - ∑ m ∈ Finset.range N, point m := by
  rw [norm_sub_rev]
  refine le_of_tendsto (((ahvrJetPartial_tendsto (i, 0)).sub_const
    (ahvrJetPartial N (i, 0))).norm.const_mul (N : ℝ)) ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  change (N : ℝ) * ‖ahvrJetPartial M (i, 0) - ahvrJetPartial N (i, 0)‖ ≤ _
  unfold ahvrJetPartial
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_subset_range.mpr hM)]
  calc
    _ ≤ (N : ℝ) * ∑ m ∈ Finset.range M \ Finset.range N,
          ‖((GP.weight m * GP.feature i 0 m : ℝ) : ℂ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)
    _ ≤ ∑ m ∈ Finset.range M \ Finset.range N, point m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => scaled_term i ?_
      exact Nat.le_of_not_gt fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_range.mpr h)
    _ ≤ _ := by
      rw [Finset.sum_sdiff_eq_sub (Finset.range_subset_range.mpr hM)]
      exact sub_le_sub (reciprocal_squares.sum_le_tsum (Finset.range M)
        (fun m _ => (point_mem m).1)) le_rfl

theorem dyadic_accuracy (i : ℕ) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n *
      ‖ahvrJetPartial (2 ^ n) (i, 0) - zetaJet (i, 0)‖) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  have ht := reciprocal_squares.hasSum.tendsto_sum_nat.comp hN
  have h := (tendsto_const_nhds (x := ∑' m : ℕ, point m)).sub ht
  rw [sub_self] at h
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
  simpa only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat] using order_zero_tail i (2 ^ n)

end Secondgen.Admission.OZDIAsym.FixedOrderZero

end
