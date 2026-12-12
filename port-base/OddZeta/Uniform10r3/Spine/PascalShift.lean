import Mathlib

/-! Integer translation of a finite monomial basis. -/
namespace UniformOddZeta

def translateBasis (n : ℕ) (b : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (i.val.choose j.val : ℤ) * b ^ (i.val - j.val)

theorem translate_zero (n : ℕ) : translateBasis n 0 = 1 := by
  ext i j
  simp only [translateBasis, Matrix.of_apply, Matrix.one_apply]
  by_cases he : i = j
  · subst j
    simp
  rw [if_neg he]
  have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
  by_cases hl : i.val < j.val
  · rw [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, zero_mul]
  · rw [zero_pow (show i.val - j.val ≠ 0 by omega), mul_zero]

/-- Only indices between the requested column and row enter the binomial convolution. -/
theorem translate_add (n : ℕ) (b c : ℤ) :
    translateBasis n b * translateBasis n c = translateBasis n (b + c) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [translateBasis, Matrix.of_apply]
  let S := (Finset.univ : Finset (Fin n)).filter (fun k => j.val ≤ k.val ∧ k.val ≤ i.val)
  let f := fun k : Fin n =>
    ((i.val.choose k.val : ℤ) * b ^ (i.val - k.val)) *
      ((k.val.choose j.val : ℤ) * c ^ (k.val - j.val))
  have trim : (∑ k, f k) = ∑ k ∈ S, f k := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro k hk hnot
    by_cases hkj : k.val < j.val
    · simp [f, Nat.choose_eq_zero_of_lt hkj]
    · have hik : i.val < k.val := by
        by_contra! h
        exact hnot (Finset.mem_filter.mpr ⟨hk, le_of_not_gt hkj, h⟩)
      simp [f, Nat.choose_eq_zero_of_lt hik]
  change (∑ k, f k) = (i.val.choose j.val : ℤ) * (b + c) ^ (i.val - j.val)
  rw [trim]
  by_cases hji : j.val ≤ i.val
  · rw [add_comm b c, add_pow, Finset.mul_sum]
    refine Finset.sum_bij (fun (k : Fin n) _ => k.val - j.val) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k hk l hl he
      have hk' := (Finset.mem_filter.mp hk).2.1
      have hl' := (Finset.mem_filter.mp hl).2.1
      apply Fin.ext
      omega
    · intro a ha
      have ha' := Finset.mem_range.mp ha
      let k : Fin n := ⟨j.val + a, by omega⟩
      have hv : k.val = j.val + a := rfl
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩ <;> omega
    · intro k hk
      obtain ⟨hjk, hki⟩ := (Finset.mem_filter.mp hk).2
      have hc : (i.val.choose k.val : ℤ) * (k.val.choose j.val : ℤ) =
          (i.val.choose j.val : ℤ) * ((i.val - j.val).choose (k.val - j.val) : ℤ) := by
        exact_mod_cast Nat.choose_mul (n := i.val) hjk
      unfold f
      rw [show i.val - j.val - (k.val - j.val) = i.val - k.val by omega]
      linear_combination (b ^ (i.val - k.val) * c ^ (k.val - j.val)) * hc
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hji), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hjk, hki⟩ := (Finset.mem_filter.mp hk).2
    exact (hji (hjk.trans hki)).elim

theorem translate_inverse (n : ℕ) (b : ℤ) :
    translateBasis n b * translateBasis n (-b) = 1 := by
  rw [translate_add, add_neg_cancel, translate_zero]

end UniformOddZeta
