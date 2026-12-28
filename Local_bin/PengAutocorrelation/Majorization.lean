import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From finite weak majorization to cubes

Comparing the sums above every threshold suffices. We prove this algebraically
by removing a smallest entry of the first family and subtracting its value
from both families, truncating at zero. The tangent lines to the square and
cube at that value give the terms needed to undo the subtraction.
-/

namespace Peng
open Finset

/-- A comparison for each subset controls all nonnegative excess sums.
The comparison subset can be smaller, and its indices can have a different type. -/
theorem excess_le_of_majorization {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ)
    (h : ∀ T ⊆ S, ∃ U ⊆ R, U.card ≤ T.card ∧ (∑ i ∈ T, f i) ≤ ∑ j ∈ U, g j)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ i ∈ S, max (f i - c) 0) ≤ ∑ j ∈ R, max (g j - c) 0 := by
  let T := S.filter fun i => c < f i
  obtain ⟨U, hU, hcard, hsum⟩ := h T (filter_subset _ _)
  calc
    _ = ∑ i ∈ T, (f i - c) := by
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · exact max_eq_left (sub_nonneg.mpr hi.le)
      · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))
    _ = (∑ i ∈ T, f i) - T.card * c := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (∑ j ∈ U, g j) - U.card * c :=
      sub_le_sub hsum (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc)
    _ = ∑ j ∈ U, (g j - c) := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ U, max (g j - c) 0 := sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => le_max_right _ _

private lemma shift_excess (a x c : ℝ) (hc : 0 ≤ c) :
    max (max (x - a) 0 - c) 0 = max (x - (a + c)) 0 := by
  rcases le_total a x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), sub_add_eq_sub_sub]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (by linarith : 0 - c ≤ 0),
        max_eq_right (by linarith : x - (a + c) ≤ 0)]

private lemma sq_excess_eq {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    x ^ 2 = max (x - a) 0 ^ 2 + 2 * a * max (x - a / 2) 0 := by
  rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (by linarith : 0 ≤ x - a / 2)]
  ring

private lemma sq_excess_le {a x : ℝ} (ha : 0 ≤ a) :
    max (x - a) 0 ^ 2 + 2 * a * max (x - a / 2) 0 ≤ x ^ 2 := by
  rcases le_total a x with hx | hx
  · exact (sq_excess_eq ha hx).ge
  rw [max_eq_right (sub_nonpos.mpr hx)]
  rcases le_total (a / 2) x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (x - a)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simpa using sq_nonneg x

private lemma cube_excess_eq {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    x ^ 3 = max (x - a) 0 ^ 3 + 3 * a * max (x - a) 0 ^ 2 +
      3 * a ^ 2 * max (x - 2 * a / 3) 0 := by
  rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (by linarith : 0 ≤ x - 2 * a / 3)]
  ring

private lemma cube_excess_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    max (x - a) 0 ^ 3 + 3 * a * max (x - a) 0 ^ 2 +
      3 * a ^ 2 * max (x - 2 * a / 3) 0 ≤ x ^ 3 := by
  rcases le_total a x with h | h
  · exact (cube_excess_eq ha h).ge
  rw [max_eq_right (sub_nonpos.mpr h)]
  rcases le_total (2 * a / 3) x with ht | ht
  · rw [max_eq_left (sub_nonneg.mpr ht)]
    have hp : 0 ≤ (x - a) ^ 2 * (x + 2 * a) := mul_nonneg (sq_nonneg _) (by positivity)
    linarith only [hp]
  · rw [max_eq_right (sub_nonpos.mpr ht)]
    simpa using pow_nonneg hx 3

/-- The two moments are proved together because the expansion of a shifted
cube uses the second moment of the shifted family. -/
theorem sq_cube_le_of_excess {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ j ∈ R, 0 ≤ g j)
    (h : ∀ c : ℝ, 0 ≤ c → (∑ i ∈ S, max (f i - c) 0) ≤ ∑ j ∈ R, max (g j - c) 0) :
    (∑ i ∈ S, f i ^ 2) ≤ (∑ j ∈ R, g j ^ 2) ∧
    (∑ i ∈ S, f i ^ 3) ≤ (∑ j ∈ R, g j ^ 3) := by
  classical
  induction S using Finset.eraseInduction generalizing f g with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with hs | hs
    · subst S
      simp only [sum_empty]
      exact ⟨sum_nonneg fun _ _ => sq_nonneg _, sum_nonneg fun j hj => pow_nonneg (hg j hj) _⟩
    obtain ⟨k, hk, hmin⟩ := S.exists_min_image f hs
    let a := f k
    have ha : 0 ≤ a := hf k hk
    have hshift (c : ℝ) (hc : 0 ≤ c) :
        (∑ i ∈ S.erase k, max (max (f i - a) 0 - c) 0) ≤
          ∑ j ∈ R, max (max (g j - a) 0 - c) 0 := by
      simp_rw [shift_excess _ _ _ hc]
      refine le_trans ?_ (h (a + c) (add_nonneg ha hc))
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => le_max_right _ _
    obtain ⟨h₂, h₃⟩ := ih k hk (fun i => max (f i - a) 0) (fun j => max (g j - a) 0)
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) hshift
    have restore (n : ℕ) (hn : n ≠ 0) :
        (∑ i ∈ S.erase k, max (f i - a) 0 ^ n) = ∑ i ∈ S, max (f i - a) 0 ^ n := by
      simpa [a, hn] using S.sum_erase_add (fun i => max (f i - a) 0 ^ n) hk
    rw [restore 2 (by decide)] at h₂
    rw [restore 3 (by decide)] at h₃
    constructor
    · calc
        _ = ∑ i ∈ S, (max (f i - a) 0 ^ 2 + 2 * a * max (f i - a / 2) 0) :=
          sum_congr rfl fun i hi => sq_excess_eq ha (hmin i hi)
        _ ≤ ∑ j ∈ R, (max (g j - a) 0 ^ 2 + 2 * a * max (g j - a / 2) 0) := by
          simp only [sum_add_distrib, ← mul_sum]
          exact add_le_add h₂ (mul_le_mul_of_nonneg_left (h (a / 2) (by positivity)) (by positivity))
        _ ≤ _ := sum_le_sum fun _ _ => sq_excess_le ha
    · calc
        _ = ∑ i ∈ S, (max (f i - a) 0 ^ 3 + 3 * a * max (f i - a) 0 ^ 2 +
            3 * a ^ 2 * max (f i - 2 * a / 3) 0) :=
          sum_congr rfl fun i hi => cube_excess_eq ha (hmin i hi)
        _ ≤ ∑ j ∈ R, (max (g j - a) 0 ^ 3 + 3 * a * max (g j - a) 0 ^ 2 +
            3 * a ^ 2 * max (g j - 2 * a / 3) 0) := by
          simp only [sum_add_distrib, ← mul_sum]
          exact add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
            (mul_le_mul_of_nonneg_left (h (2 * a / 3) (by positivity)) (by positivity))
        _ ≤ _ := sum_le_sum fun j hj => cube_excess_le ha (hg j hj)

/-- Finite weak majorization implies the comparison of sums of cubes. -/
theorem cube_le_of_majorization {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ j ∈ R, 0 ≤ g j)
    (h : ∀ T ⊆ S, ∃ U ⊆ R, U.card ≤ T.card ∧ (∑ i ∈ T, f i) ≤ ∑ j ∈ U, g j) :
    (∑ i ∈ S, f i ^ 3) ≤ ∑ j ∈ R, g j ^ 3 :=
  (sq_cube_le_of_excess S R f g hf hg (excess_le_of_majorization S R f g h)).2

end Peng
