-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Accuracy

/-! A complete segment of an unflagged trajectory has the predicted contraction. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {r t k x : ℕ}

theorem bit_height (x : ℕ) (hx : 0 < x) : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by
  have ht : (2 : ℝ) ^ (Nat.log 2 x) ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have he := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at he
  have h := mul_le_mul_of_nonneg_left
    (show 1 / 2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (Nat.log 2 x))
  linarith only [he, h]

theorem balanced_err (hr : 2 ≤ r) (h : Balanced r t (oddCount x t)) :
    |2 * (oddCount x t : ℝ) - (t : ℝ)| ≤ 2 * t / (r : ℝ) := by
  obtain ⟨a, b⟩ := h
  have h1 : ((r : ℝ) - 2) * t ≤ 2 * r * oddCount x t := by
    have he : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub hr]; norm_num
    rw [← he]
    exact_mod_cast a
  have h2 : 2 * (r : ℝ) * oddCount x t ≤ (r + 2) * (t : ℝ) := by exact_mod_cast b
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
    ← abs_mul, abs_le]
  constructor <;> linarith only [h1, h2]

theorem accuracy_block (hx : 0 < x) (ht : 2 ^ t ≤ x) (hr : 1024 ≤ r)
    (hs : r ≤ t) (h : Balanced r t (oddCount x t)) :
    Accurate x t (3 * t / (r : ℝ)) ∧ Real.log (advance x t) + (t : ℝ) / 8 ≤ Real.log x := by
  have hr' : (1024 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 1 ≤ (t : ℝ) / r := (one_le_div (by positivity)).mpr (by exact_mod_cast hs)
  have hu : 1024 * ((t : ℝ) / r) ≤ t := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg t)
  have e := balanced_err (by omega) h
  have he : |((oddCount x t : ℝ) - t / 2) * Real.log 3| ≤ 2 * t / (r : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [Real.log_three_gt_d9] : 0 ≤ Real.log 3)]
    have hg : Real.log 3 ≤ 2 := by linarith only [Real.log_three_lt_d9]
    refine (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans ?_
    conv_lhs => rhs; rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [← abs_mul,
      show ((oddCount x t : ℝ) - t / 2) * 2 = 2 * oddCount x t - t by ring]
  obtain ⟨hl, hh⟩ := height_eq hx ht
  have hd := mul_le_mul_of_nonneg_right drop_range.1 (Nat.cast_nonneg t)
  rw [abs_le] at he
  have h2 : 2 * (t : ℝ) / r = 2 * (t / r : ℝ) := by ring
  have h3 : 3 * (t : ℝ) / r = 3 * (t / r : ℝ) := by ring
  refine ⟨⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith only [h1, hu, e, he, hl, hh, hd, h2, h3]

theorem next_block (hx : 0 < x) (big : 2 ^ 40 ≤ k)
    (high : 2048 * k ^ 2 ≤ Nat.log 2 x) (hf : ¬Fault k x) :
    let r := Nat.sqrt k
    let t := lengthAt k x
    0 < t ∧ (t : ℝ) ≤ 2 * Real.log x / r ∧
      Accurate x t (3 * t / (r : ℝ)) ∧ Real.log (advance x t) + (t : ℝ) / 8 ≤ Real.log x := by
  let r := Nat.sqrt k
  let t := lengthAt k x
  have hr : 1024 ≤ r := by
    unfold r
    exact Nat.le_sqrt'.mpr (by omega)
  have ht : r ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
    ((Nat.sqrt_le k).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans (by omega)))
  have hu : 2 ^ t ≤ x :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans (Nat.pow_log_le_self _ hx.ne')
  have h : Balanced r t (oddCount x t) :=
    of_not_not (fun hn => hf (.inr ⟨high, hn⟩))
  refine ⟨by change 0 < t; omega, ?_, accuracy_block hx hu hr ht h⟩
  change (t : ℝ) ≤ 2 * Real.log x / (r : ℝ)
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (by exact_mod_cast (show t * r ≤ Nat.log 2 x from Nat.div_mul_le_self _ _))
    (bit_height x hx)

end CollatzLocal.Power
end
