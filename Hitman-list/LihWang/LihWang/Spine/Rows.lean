import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary bounds for the row-supported Lih–Wang problem. -/


namespace LihWang

def DS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

noncomputable def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (1 : ℝ) / (n : ℝ)

def RowSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ r ∧ ∀ i, i ∉ I → ∀ j, A i j = J n i j

noncomputable def X {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (n : ℝ) * A i j - 1

section

variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {I : Finset (Fin n)}

theorem X_eq_scaled_sub (hn : 1 ≤ n) (i j : Fin n) :
    X A i j = (n : ℝ) * (A i j - J n i j) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n from hn)).ne'
  change (n : ℝ) * A i j - 1 = (n : ℝ) * (A i j - 1 / (n : ℝ))
  rw [mul_sub, one_div, mul_inv_cancel₀ hn0]

theorem X_off_rows (hn : 1 ≤ n)
    (hout : ∀ i, i ∉ I → ∀ j, A i j = J n i j) {i : Fin n}
    (hi : i ∉ I) (j : Fin n) : X A i j = 0 := by
  rw [X_eq_scaled_sub hn, hout i hi j, sub_self, mul_zero]

theorem X_row_sum (hA : DS A) (i : Fin n) : ∑ j, X A i j = 0 := by
  simp [X, Finset.sum_sub_distrib, ← Finset.mul_sum, hA.2.1 i]

theorem X_col_sum (hA : DS A) (j : Fin n) : ∑ i, X A i j = 0 := by
  simp [X, Finset.sum_sub_distrib, ← Finset.mul_sum, hA.2.2 j]

theorem X_col_sum_on (hn : 1 ≤ n) (hA : DS A)
    (hout : ∀ i, i ∉ I → ∀ j, A i j = J n i j) (j : Fin n) :
    ∑ i ∈ I, X A i j = 0 := by
  calc
    ∑ i ∈ I, X A i j = ∑ i, X A i j :=
      Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => X_off_rows hn hout hi j)
    _ = 0 := X_col_sum hA j

theorem X_lower (hA : DS A) (i j : Fin n) : -1 ≤ X A i j := by
  change -1 ≤ (n : ℝ) * A i j - 1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith only [mul_nonneg hn (hA.1 i j)]

/-- Sum the nonnegative entries of X+1 over the supporting rows.
    No padding of the support to exactly r elements is needed. -/
theorem X_upper (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (hr : 1 ≤ r) (i j : Fin n) : X A i j ≤ (r : ℝ) - 1 := by
  obtain ⟨S, hcard, hout⟩ := hs
  by_cases hi : i ∈ S
  · have hsum : ∑ a ∈ S, (X A a j + 1) = (S.card : ℝ) := by
      rw [Finset.sum_add_distrib, X_col_sum_on hn hA hout j]
      simp
    have hsingle : X A i j + 1 ≤ ∑ a ∈ S, (X A a j + 1) :=
      Finset.single_le_sum (f := fun a => X A a j + 1)
        (fun a _ => by linarith only [X_lower hA a j]) hi
    have hc : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard
    linarith only [hsingle, hsum, hc]
  · rw [X_off_rows hn hout hi j]
    exact sub_nonneg.mpr (by exact_mod_cast hr)

theorem X_abs_le (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (hr : 2 ≤ r) (i j : Fin n) : |X A i j| ≤ (r : ℝ) - 1 := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact abs_le.mpr ⟨by linarith only [hr', X_lower hA i j],
    X_upper hn hA hs (by omega) i j⟩

theorem eq_J_of_one (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (hr : r ≤ 1) : A = J n := by
  obtain ⟨S, hcard, hout⟩ := hs
  have hs1 : RowSupport A 1 := ⟨S, hcard.trans hr, hout⟩
  have hnonpos (i j : Fin n) : X A i j ≤ 0 := by
    simpa using X_upper hn hA hs1 (by decide) i j
  apply Matrix.ext
  intro i j
  have hsingle : -X A i j ≤ ∑ b, -X A i b :=
    Finset.single_le_sum (f := fun b => -X A i b)
      (fun b _ => neg_nonneg.mpr (hnonpos i b)) (Finset.mem_univ j)
  rw [Finset.sum_neg_distrib, X_row_sum hA i, neg_zero] at hsingle
  have hz : X A i j = 0 := by linarith only [hsingle, hnonpos i j]
  rw [X_eq_scaled_sub hn] at hz
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n from hn)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn0)

/-- The affine chord of the positive part on the interval [-1,r-1]. -/
theorem X_pos_chord (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (hr : 1 ≤ r) (i j : Fin n) :
    (r : ℝ) * max (X A i j) 0 ≤ ((r : ℝ) - 1) * (X A i j + 1) := by
  rcases le_total 0 (X A i j) with h | h
  · rw [max_eq_left h]
    apply sub_nonneg.mp
    rw [show ((r : ℝ) - 1) * (X A i j + 1) - (r : ℝ) * X A i j =
      ((r : ℝ) - 1) - X A i j by ring]
    exact sub_nonneg.mpr (X_upper hn hA hs hr i j)
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hr))
      (by linarith only [X_lower hA i j])

theorem X_row_abs_eq (hA : DS A) (i : Fin n) :
    ∑ j, |X A i j| = 2 * ∑ j, max (X A i j) 0 := by
  have hp (x : ℝ) : |x| = 2 * max x 0 - x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  calc
    ∑ j, |X A i j| = ∑ j, (2 * max (X A i j) 0 - X A i j) :=
      Finset.sum_congr rfl (fun j _ => hp (X A i j))
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, X_row_sum hA i, sub_zero]

theorem X_row_abs_scaled_le (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (hr : 1 ≤ r) (i : Fin n) :
    (r : ℝ) * (∑ j, |X A i j|) ≤ 2 * ((r : ℝ) - 1) * (n : ℝ) := by
  have hsum : (∑ j, (r : ℝ) * max (X A i j) 0) ≤
      ∑ j, ((r : ℝ) - 1) * (X A i j + 1) :=
    Finset.sum_le_sum (fun j _ => X_pos_chord hn hA hs hr i j)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    X_row_sum hA i, zero_add] at hsum
  have hones : (∑ _j : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  rw [hones] at hsum
  rw [X_row_abs_eq hA i]
  rw [mul_left_comm (r : ℝ) 2, mul_assoc 2 ((r : ℝ) - 1)]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem X_row_mean_abs_le (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r)
    (hr : 1 ≤ r) (i : Fin n) :
    (∑ j, |X A i j|) / (n : ℝ) ≤ 2 * ((r : ℝ) - 1) / (r : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (show 0 < n from hn)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (show 0 < r from hr)
  rw [div_le_div_iff₀ hn' hr', mul_comm _ (r : ℝ)]
  exact X_row_abs_scaled_le hn hA hs hr i

end

end LihWang
