import CX_CUT_UNCONDITIONAL
import CX_CUT_UNCONDITIONAL.Spine.PolyRoots
import CX_CUT_UNCONDITIONAL.Spine.CutPrimes
import CX_CUT_UNCONDITIONAL.Spine.KernelBound

/-! E07, the unrestricted polynomial moment estimate in the frozen target. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment Finset

private theorem filtered_cut_sum (xs : List ℤ) (k : ℕ) :
    moment (oneCut (filtered xs)) k =
      ∑ p ∈ cutPoints k, 13 * part (filtered xs) k p := by
  change 13 * (∑ p ∈ Icc 2 (2^k), part (filtered xs) k p) - 0 = _
  rw [sub_zero, Finset.mul_sum, cutPoints, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p _
  split_ifs with h
  · rfl
  · simp [part, oneCut, cut, h]

private theorem filtered_part_bound (xs : List ℤ) (k p : ℕ) (hk : 100 ≤ k)
    (hmem : p ∈ cutPoints k) :
    |13 * part (filtered xs) k p| ≤
      (xs.length : ℝ) * (7/6 : ℝ)^k * (22/5) *
        (if k < p ∧ Nat.Prime p then 1 / (p : ℝ) else 0) := by
  have hc : (p-1)^9 < 3^(4*k) := (Finset.mem_filter.mp hmem).2
  by_cases hp : k < p ∧ Nat.Prime p
  · have eq : 13 * part (filtered xs) k p =
        (roots xs p : ℝ) *
          (13 * Real.log (p : ℝ) * (169/42 - 13 * Real.log (p : ℝ) / (k : ℝ)) *
            lag k (13 * Real.log (p : ℝ)) / (p : ℝ)^7) := by
      simp only [part, oneCut, cut, filtered, primeRow, if_pos hc, if_pos hp]
      ring
    have hd : (roots xs p : ℝ) ≤ (xs.length : ℝ) := by
      exact_mod_cast roots_le_length xs p hp.2
    rw [eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), if_pos hp]
    refine (mul_le_mul hd (filtered_kernel k p hk hp.1) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
    ring
  · simp only [part, oneCut, cut, filtered, primeRow, if_pos hc, if_neg hp,
      zero_div, zero_mul, mul_zero, abs_zero, le_refl]

theorem CX_CUT_E07 (xs : List ℤ) (_hxs : xs ≠ []) (k : ℕ) (hk : 100 ≤ k) :
    |moment (oneCut (filtered xs)) k| ≤
      (xs.length : ℝ) *
      (7 / 6 : ℝ)^k *
      (22 / 5 : ℝ) *
      (Real.log
        ((k : ℝ) / (2 * Real.log (k : ℝ))) +
        (3 / 2 : ℝ) / Real.log (k : ℝ)) := by
  rw [filtered_cut_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun p hp => filtered_part_bound xs k p hk hp)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (cut_prime_tail k hk) (by positivity)

end CutConstruction
end
