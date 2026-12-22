import URHPivot.Spine.LastBlock

/-! Embed a vector into the last quarter of the grid by zero extension. -/
set_option autoImplicit false

namespace URHConditional.Pivot

def highIdx {n : ℕ} (i : Fin n) : Fin (4*n) :=
  ⟨3*n + i.val, by omega⟩

def liftHigh {n : ℕ} (x : Fin n → ℚ) (i : Fin (4*n)) : ℚ :=
  if h : 3*n ≤ i.val then x ⟨i.val - 3*n, by omega⟩ else 0

theorem high_sum {n : ℕ} (x : Fin n → ℚ) (f : Fin (4*n) → ℚ) :
    (∑ i, f i * liftHigh x i) = ∑ i, f (highIdx i) * x i := by
  have inj : Function.Injective (@highIdx n) := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (show 3*n + i.val = 3*n + j.val from congrArg Fin.val h)
  have atHigh (i : Fin n) : liftHigh x (highIdx i) = x i := by
    have hi : 3*n ≤ (highIdx i).val := Nat.le_add_right _ _
    rw [liftHigh, dif_pos hi]
    apply congrArg x
    apply Fin.ext
    change 3*n + i.val - 3*n = i.val
    omega
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin n)).image highIdx, f i * liftHigh x i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have low : ¬ 3*n ≤ i.val := by
        intro h
        apply hi
        let k : Fin n := ⟨i.val - 3*n, by omega⟩
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change 3*n + (i.val - 3*n) = i.val
        omega
      rw [liftHigh, dif_neg low, mul_zero]
    _ = _ := by
      rw [Finset.sum_image inj.injOn]
      simp only [atHigh]

theorem high_entry {n : ℕ} (c : Code) (i j : Fin n) :
    matrix c (4*n) (highIdx i) (highIdx j) = lastBlock c n i j := rfl

end URHConditional.Pivot
