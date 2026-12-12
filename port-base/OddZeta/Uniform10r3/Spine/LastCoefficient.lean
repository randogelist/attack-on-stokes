import OddZeta.Uniform10r3.Spine.Hankel

/-! Extract the final nonzero coefficient of a finite Hankel relation. -/
noncomputable section
namespace UniformOddZeta

theorem last_coefficient (b : ℕ) (c : Fin (b + 1) → ℝ) (hc : c ≠ 0) :
    ∃ (s : ℕ) (d : ℕ → ℝ), s ≤ b ∧ d s ≠ 0 ∧ ∀ f : ℕ → ℝ,
      (∑ j : Fin (b + 1), f j.val * c j) =
        (∑ j ∈ Finset.range s, f j * d j) + f s * d s := by
  classical
  let d : ℕ → ℝ := fun j => if h : j < b + 1 then c ⟨j, h⟩ else 0
  have hd (j : Fin (b + 1)) : d j.val = c j := by
    unfold d
    rw [dif_pos j.isLt]
  let S := (Finset.range (b + 1)).filter (fun j => d j ≠ 0)
  have hn : ∃ j : Fin (b + 1), c j ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  obtain ⟨j, hj⟩ := hn
  have hS : S.Nonempty :=
    ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, by rw [hd]; exact hj⟩⟩
  let s := S.max' hS
  have hs : s ∈ S := Finset.max'_mem S hS
  obtain ⟨hsb, hds⟩ := Finset.mem_filter.mp hs
  have hle : s ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hsb)
  refine ⟨s, d, hle, hds, ?_⟩
  intro f
  calc
    _ = ∑ i ∈ Finset.range (b + 1), f i * d i := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · exact fun i _ => Finset.mem_range.mpr i.isLt
      · exact fun _ _ _ _ h => Fin.ext h
      · intro i hi
        exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        exact congrArg (f i.val * ·) (hd i).symm
    _ = ∑ i ∈ Finset.range (s + 1), f i * d i := by
      symm
      have sub : Finset.range (s + 1) ⊆ Finset.range (b + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi)
          (Nat.succ_le_succ hle))
      refine Finset.sum_subset sub ?_
      intro i hi hi'
      have hz : d i = 0 := by
        by_contra hne
        have hmem : i ∈ S := Finset.mem_filter.mpr ⟨hi, hne⟩
        have his : i ≤ s := Finset.le_max' S i hmem
        exact hi' (Finset.mem_range.mpr (Nat.lt_succ_of_le his))
      rw [hz, mul_zero]
    _ = _ := by rw [Finset.sum_range_succ]

end UniformOddZeta
