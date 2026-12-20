import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Endpoint
import Mathlib.Algebra.BigOperators.Intervals

/-! Integer-site recurrence for the rational coordinates of §50.
The remainder product vanishes at both ends of a period. This permits
the calculation to include the step crossing a multiple of n. -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Finset

private theorem weighted_psi {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (m : ℚ) * psi n m = (m : ℚ) / 2 -
      ((m % n : ℕ) : ℚ) * ((n : ℚ) - ((m % n : ℕ) : ℚ)) / (2 * (n : ℚ)) := by
  by_cases hm : m = 0
  · simp [hm]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold psi
  field_simp [hn', hm'] <;> ring

private theorem remainder_product_step {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (((m+1) % n : ℕ) : ℚ) * ((n : ℚ) - (((m+1) % n : ℕ) : ℚ)) =
      (((m % n : ℕ) : ℚ) + 1) * ((n : ℚ) - (((m % n : ℕ) : ℚ) + 1)) := by
  have hadd : (m+1) % n = (m % n + 1) % n := by rw [Nat.mod_add_mod]
  rw [hadd]
  by_cases h : m % n + 1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
  · have he : m % n + 1 = n := le_antisymm (Nat.mod_lt m hn) (le_of_not_gt h)
    have he' : ((m % n : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast he
    rw [he, Nat.mod_self, Nat.cast_zero, zero_mul, he', sub_self, mul_zero]

/-- The first step also holds at m = 0, where the left endpoint has weight zero. -/
theorem psi_step {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((m : ℚ) + 1) * psi n (m+1) - (m : ℚ) * psi n m =
      ((m : ℚ) + 1/2) / (n : ℚ) - ((m / n : ℕ) : ℚ) := by
  have hs := weighted_psi hn (m+1)
  rw [Nat.cast_add, Nat.cast_one, remainder_product_step hn m] at hs
  have he : ((m % n : ℕ) : ℚ) + (n : ℚ) * ((m / n : ℕ) : ℚ) = (m : ℚ) := by
    exact_mod_cast Nat.mod_add_div m n
  rw [hs, weighted_psi hn m, ← he]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn'] <;> ring

theorem psi_one {n : ℕ} (hn : 0 < n) : psi n 1 = 1 / (2 * (n : ℚ)) := by
  simpa only [Nat.cast_zero, zero_add, one_mul, zero_mul, sub_zero, Nat.zero_div,
    div_div] using psi_step hn 0

private def correction (N m : ℕ) : ℚ :=
  (∑ n ∈ Icc 1 (N-1), muQ n * psi n m) - mass N * psi N m

private theorem correction_step {N : ℕ} (hN : 0 < N) (m : ℕ) :
    ((m : ℚ) + 1) * correction N (m+1) - (m : ℚ) * correction N m =
      floorResidual N m - 1 := by
  have hs :
      ((m : ℚ) + 1) * (∑ n ∈ Icc 1 (N-1), muQ n * psi n (m+1)) -
        (m : ℚ) * (∑ n ∈ Icc 1 (N-1), muQ n * psi n m) =
      ((m : ℚ) + 1/2) * (mass N / (N : ℚ)) -
        ∑ n ∈ Icc 1 (N-1), muQ n * ((m / n : ℕ) : ℚ) := by
    rw [mass_div hN, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hp : 0 < n := (mem_Icc.mp hn).1
    calc
      _ = muQ n * (((m : ℚ) + 1) * psi n (m+1) - (m : ℚ) * psi n m) := by ring
      _ = _ := by rw [psi_step hp m]; ring
  unfold correction floorResidual
  calc
    _ = (((m : ℚ) + 1) * (∑ n ∈ Icc 1 (N-1), muQ n * psi n (m+1)) -
         (m : ℚ) * (∑ n ∈ Icc 1 (N-1), muQ n * psi n m)) -
        mass N * (((m : ℚ) + 1) * psi N (m+1) - (m : ℚ) * psi N m) := by ring
    _ = _ := by rw [hs, psi_step hN m]; ring

private theorem weighted_mean {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    (m : ℚ) * meanValue N m = (m : ℚ) - 1 + (m : ℚ) * correction N m := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (show m ≠ 0 by omega)
  rw [meanValue_eq hN]
  unfold correction
  field_simp [hm'] <;> ring

theorem meanValue_one {N : ℕ} (hN : 2 ≤ N) : meanValue N 1 = 0 := by
  have hc := correction_step (show 0 < N by omega) 0
  simp [floorResidual] at hc
  simpa [hc] using weighted_mean hN (le_refl 1)

theorem meanValue_step {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    ((m : ℚ) + 1) * meanValue N (m+1) =
      (m : ℚ) * meanValue N m + floorResidual N m := by
  have hs := weighted_mean hN (show 1 ≤ m+1 by omega)
  rw [Nat.cast_add, Nat.cast_one] at hs
  rw [hs, weighted_mean hN hm]
  linarith only [correction_step (show 0 < N by omega) m]

theorem meanValue_zero {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) :
    meanValue N m = 0 := by
  revert hmN
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => meanValue_one hN
  | succ j hj ih =>
    intro hjN
    have hs := meanValue_step hN hj
    rw [ih (by omega), floorResidual_zero (N := N) hj (by omega), mul_zero, add_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by positivity)

theorem meanValue_sum {N m : ℕ} (hN : 2 ≤ N) (hm : N ≤ m) :
    (m : ℚ) * meanValue N m = ∑ l ∈ Ico N m, floorResidual N l := by
  induction m, hm using Nat.le_induction with
  | base => simp [meanValue_zero hN (show 1 ≤ N by omega) le_rfl]
  | succ j hj ih =>
    rw [Nat.cast_add, Nat.cast_one, meanValue_step hN (show 1 ≤ j by omega), ih,
      Finset.sum_Ico_succ_top hj]

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
