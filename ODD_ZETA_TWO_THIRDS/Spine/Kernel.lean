import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
BX08 [R]. The centered arguments are y = zn and y_* = an.
The last exponent is the natural quotient (s*n)/2, exact for even n.
-/
noncomputable section

namespace OddZetaTwoThirds.Kernel

def R (n s : ℕ) (t : ℝ) : ℝ :=
  ((n.factorial : ℝ) / ∏ k ∈ Finset.range (n + 1), (t + (k : ℝ))) ^ s

def shift (n : ℕ) (z : ℝ) : ℝ := z * (n : ℝ) - (n : ℝ) / 2

theorem R_pos (n s : ℕ) {t : ℝ} (ht : 0 < t) : 0 < R n s t := by
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold R
  refine pow_pos (div_pos hf (Finset.prod_pos ?_)) s
  intro k _
  exact add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg k)

theorem shift_pos {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : 10 ≤ a) : 0 < shift n a := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold shift
  linarith only [hn', mul_le_mul_of_nonneg_right ha hn'.le]

theorem shift_mono (n : ℕ) {a z : ℝ} (haz : a ≤ z) : shift n a ≤ shift n z := by
  unfold shift
  linarith only [mul_le_mul_of_nonneg_right haz (Nat.cast_nonneg n)]

/-- The factorial cancels before any inequalities are applied. -/
theorem ratio_eq (n s : ℕ) (u v : ℝ) :
    R n s v / R n s u =
      (∏ k ∈ Finset.range (n + 1), (u + (k : ℝ)) / (v + (k : ℝ))) ^ s := by
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold R
  rw [← div_pow, Finset.prod_div_distrib, div_div_div_cancel_left' _ _ hf.ne']

theorem factor_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    {i j : ℕ} (hij : i ≤ j) :
    (u + (i : ℝ)) / (v + (i : ℝ)) ≤ (u + (j : ℝ)) / (v + (j : ℝ)) := by
  have hv : 0 < v := hu.trans_le huv
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg i))
    (add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg j))).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hij')]

theorem last_factor {n : ℕ} (hn : 0 < n) (a z : ℝ) :
    (shift n a + (n : ℝ)) / (shift n z + (n : ℝ)) =
      (a + 1 / 2) / (z + 1 / 2) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he (x : ℝ) : shift n x + (n : ℝ) = (x + 1 / 2) * (n : ℝ) := by
    unfold shift
    ring
  rw [he, he, mul_div_mul_right _ _ hn'.ne']

theorem product_bound {n : ℕ} {a z : ℝ} (hn : 0 < n) (ha : 10 ≤ a) (haz : a ≤ z) :
    (∏ k ∈ Finset.range (n + 1), (shift n a + (k : ℝ)) / (shift n z + (k : ℝ))) ≤
      ((a + 1 / 2) / (z + 1 / 2)) ^ (n + 1) := by
  have hu := shift_pos hn ha
  have hv := shift_pos hn (ha.trans haz)
  calc
    _ ≤ ∏ _k ∈ Finset.range (n + 1), (a + 1 / 2) / (z + 1 / 2) := by
      apply Finset.prod_le_prod
      · intro k _
        exact (div_pos (add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg k))
          (add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg k))).le
      · intro k hk
        have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        exact (factor_mono hu (shift_mono n haz) hkn).trans_eq (last_factor hn a z)
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

theorem ratio_le_endpoint {n : ℕ} (s : ℕ) {a z : ℝ}
    (hn : 0 < n) (ha : 10 ≤ a) (haz : a ≤ z) :
    R n s (shift n z) / R n s (shift n a) ≤
      ((a + 1 / 2) / (z + 1 / 2)) ^ (s * (n + 1)) := by
  have hu := shift_pos hn ha
  have hv := shift_pos hn (ha.trans haz)
  rw [ratio_eq, Nat.mul_comm s (n + 1), pow_mul]
  refine pow_le_pow_left₀ (Finset.prod_nonneg ?_) (product_bound hn ha haz) s
  intro k _
  exact (div_pos (add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg k))
    (add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg k))).le

theorem endpoint_sq {a z : ℝ} (ha : 10 ≤ a) (haz : a ≤ z) :
    ((a + 1 / 2) / (z + 1 / 2)) ^ 2 ≤ a / z := by
  have hz : 0 < z := by linarith
  have hp : 0 ≤ a * z - 1 / 4 := by
    nlinarith only [ha, haz, mul_le_mul_of_nonneg_right ha hz.le]
  rw [div_pow]
  apply (div_le_div_iff₀ (show 0 < (z + 1 / 2) ^ 2 by positivity) hz).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr haz) hp]

theorem endpoint_bound (n s : ℕ) {a z : ℝ} (ha : 10 ≤ a) (haz : a ≤ z) :
    ((a + 1 / 2) / (z + 1 / 2)) ^ (s * (n + 1)) ≤ (a / z) ^ (s * n / 2) := by
  have ha' : 0 < a := by linarith
  have hz : 0 < z := ha'.trans_le haz
  have hp : 0 ≤ (a + 1 / 2) / (z + 1 / 2) := by positivity
  have hq : (a + 1 / 2) / (z + 1 / 2) ≤ 1 :=
    (div_le_one₀ (show 0 < z + 1 / 2 by positivity)).mpr (by linarith only [haz])
  have he : 2 * (s * n / 2) ≤ s * (n + 1) := by
    rw [Nat.mul_comm 2]
    exact (Nat.div_mul_le_self (s * n) 2).trans (Nat.mul_le_mul_left s (Nat.le_succ n))
  refine (pow_le_pow_of_le_one hp hq he).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (endpoint_sq ha haz) _

/-- BX08 [R] in reciprocal form, using only natural powers. -/
theorem ratio_bound {n : ℕ} (s : ℕ) {a z : ℝ}
    (hn : 0 < n) (ha : 10 ≤ a) (haz : a ≤ z) :
    R n s (shift n z) / R n s (shift n a) ≤ 1 / (z / a) ^ (s * n / 2) := by
  rw [← one_div_pow, one_div_div]
  exact (ratio_le_endpoint s hn ha haz).trans (endpoint_bound n s ha haz)

end OddZetaTwoThirds.Kernel

end
