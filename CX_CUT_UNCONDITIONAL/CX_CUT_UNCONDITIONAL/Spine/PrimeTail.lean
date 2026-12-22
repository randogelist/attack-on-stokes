import UniversalRows

/-! Finite partial summation for the reciprocal-prime tail. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open Finset

private theorem log_tail_increment {l x y : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hy : 0 < y) : Real.log (x / l) + (y - x) / y ≤ Real.log (y / l) := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at ht
  rw [Real.log_div hx.ne' hl.ne', Real.log_div hy.ne' hl.ne', sub_div, div_self hy.ne']
  linarith only [ht]

private theorem prime_tail_step {l x y A B u v C : ℝ}
    (hl : 0 < l) (hx : 0 < x) (hxy : x ≤ y) (hB : B ≤ x - l + C)
    (hv : v = u * y) (h : A + (x - l + C - B) / x ≤ Real.log (x / l) + C / l) :
    A + u + (y - l + C - (B + v)) / y ≤ Real.log (y / l) + C / l := by
  have hy := hx.trans_le hxy
  have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr hB) hx hxy
  have he : A + u + (y - l + C - (B + v)) / y =
      A + (x - l + C - B) / y + (y - x) / y := by
    rw [hv]
    field_simp <;> ring
  rw [he]
  linarith only [hd, h, log_tail_increment hl hx hy]

/-- Carry the unused part of the logarithmic bound through the induction,
dividing it by the logarithm of the current endpoint. -/
theorem prime_reciprocal_tail (k n : ℕ) (hk : 100 ≤ k) (hkn : k ≤ n)
    (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ m : ℕ, k ≤ m → m ≤ n →
      (∑ p ∈ Ioc k m, if Nat.Prime p then Real.log (p : ℝ) / (p : ℝ) else 0) ≤
        Real.log (m : ℝ) - Real.log (k : ℝ) + C) :
    (∑ p ∈ Ioc k n, if Nat.Prime p then 1 / (p : ℝ) else 0) ≤
      Real.log (Real.log (n : ℝ) / Real.log (k : ℝ)) + C / Real.log (k : ℝ) := by
  let a (p : ℕ) : ℝ := if Nat.Prime p then 1 / (p : ℝ) else 0
  let b (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) / (p : ℝ) else 0
  let L (m : ℕ) := Real.log (m : ℝ)
  have hL (m : ℕ) (hm : k ≤ m) : 0 < L m :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hb (p : ℕ) : b p = a p * L p := by
    unfold b a L
    split_ifs <;> ring
  have bound (m : ℕ) (hm : k ≤ m) (hmn : m ≤ n) :
      (∑ p ∈ Ioc k m, b p) ≤ L m - L k + C := by
    rcases hm.eq_or_lt with he | hlt
    · subst m
      simpa only [Ioc_self, sum_empty, sub_self, zero_add] using hC
    · exact hB m hlt.le hmn
  have aux : ∀ m : ℕ, k ≤ m → m ≤ n →
      (∑ p ∈ Ioc k m, a p) + (L m - L k + C - ∑ p ∈ Ioc k m, b p) / L m ≤
        Real.log (L m / L k) + C / L k := by
    intro m hm
    refine Nat.le_induction ?_ ?_ m hm
    · intro _
      simp only [Ioc_self, sum_empty, sub_self, zero_add, sub_zero,
        div_self (hL k le_rfl).ne', Real.log_one, le_refl]
    · intro j hj ih hjn
      have hj' : j ≤ n := by omega
      have hmono : L j ≤ L (j + 1) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.le_succ j))
      rw [sum_Ioc_succ_top hj a, sum_Ioc_succ_top hj b]
      exact prime_tail_step (hL k le_rfl) (hL j hj) hmono (bound j hj hj')
        (hb (j + 1)) (ih hj')
  exact (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (bound n hkn le_rfl)) (hL n hkn).le)).trans (aux n hkn le_rfl)

end CutConstruction
end
