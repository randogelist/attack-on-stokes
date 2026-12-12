import Mathlib

/-!
For k in [1,16] divide by a power of two until 1 ≤ y ≤ 2.
In the logarithm series the argument (y−1)/(y+1) is at most 1/3.
Forty terms give absolute error less than 10⁻³⁶, including the contribution
from log 2. The exponential estimate is for one scaled argument.
-/

noncomputable section
namespace BKQ

def emLogBlock (y : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 40, ((y - 1) / (y + 1)) ^ (2*i+1) / (2*i+1)

private theorem emLogBlock_error (y : ℝ) (hy : 1 ≤ y) (hu : y ≤ 2) :
    |Real.log y - emLogBlock y| ≤ (1 : ℝ) / 10^38 := by
  let x := (y - 1) / (y + 1)
  have hp : 0 < y + 1 := by linarith
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hy) hp.le
  have hq : x ≤ 1 / 3 := (div_le_iff₀ hp).mpr (by linarith)
  have he : (1 + x) / (1 - x) = y := by
    apply (div_eq_iff (by linarith : 1 - x ≠ 0)).mpr
    unfold x
    field_simp <;> ring
  have h := Real.sum_range_sub_log_div_le
    (by rw [abs_of_nonneg hx]; linarith : |x| < 1) 40
  rw [he, abs_of_nonneg hx] at h
  have hd : (8 : ℝ) / 9 ≤ 1 - x^2 := by nlinarith
  have hb : x ^ (2*40+1 : ℕ) / (1 - x^2) ≤ (1 : ℝ) / (2 * 10^38) := by
    refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ hx hq (2*40+1))
      (by norm_num : (0 : ℝ) < 8 / 9) hd).trans ?_
    norm_num
  have ha := abs_le.mp (h.trans hb)
  change |Real.log y - 2 * ∑ i ∈ Finset.range 40, x ^ (2*i+1) / (2*i+1)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2]

def emLogShift (k : ℕ) : ℕ :=
  if k ≤ 2 then 0 else if k ≤ 4 then 1 else if k ≤ 8 then 2 else 3

def emLogApprox (k : ℕ) : ℝ :=
  emLogBlock ((k : ℝ) / 2 ^ emLogShift k) + (emLogShift k : ℝ) * emLogBlock 2

theorem emLogApprox_error (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) :
    |Real.log k - emLogApprox k| ≤ (1 : ℝ) / 10^36 := by
  have hr : 1 ≤ (k : ℝ) / 2 ^ emLogShift k ∧ (k : ℝ) / 2 ^ emLogShift k ≤ 2 ∧
      (emLogShift k : ℝ) ≤ 3 := by
    interval_cases k <;> norm_num [emLogShift]
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hl)
  have h1 := emLogBlock_error _ hr.1 hr.2.1
  rw [Real.log_div hk.ne' (by positivity), Real.log_pow] at h1
  have h2 := emLogBlock_error 2 (by norm_num) le_rfl
  have hb := mul_le_mul hr.2.2 h2 (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (emLogShift k)), ← abs_mul] at hb
  unfold emLogApprox
  rw [abs_le] at h1 hb ⊢
  constructor <;> linarith only [h1.1, h1.2, hb.1, hb.2]

def emExpBlock (x : ℂ) : ℂ :=
  ∑ m ∈ Finset.range 37, x ^ m / (m.factorial : ℂ)

theorem emExpBlock_error (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - emExpBlock x‖ ≤ (1 : ℝ) / 10^36 := by
  have hp : ‖x‖ ^ 37 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have he := Complex.exp_bound' (x := x) (n := 37) (by
    norm_num
    linarith)
  refine he.trans ?_
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  norm_num [Nat.factorial]

end BKQ
end
