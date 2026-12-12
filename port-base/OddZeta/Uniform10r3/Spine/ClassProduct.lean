import OddZeta.Uniform10r3.Spine.ResidueBlocks

/-! Concatenate the integral basis changes and place the rational class
matrices on the diagonal of a single matrix indexed by pairs. -/
namespace UniformOddZeta
open scoped Matrix

theorem class_product {p k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℤ) (A : Matrix (Fin k) (Fin k) ℚ) (n : ℕ)
    (L R : ι → Matrix (Fin k) (Fin n) ℤ) (B : ι → Matrix (Fin n) (Fin n) ℚ)
    (hA : A = ∑ c, (L c).map (fun x => (x : ℚ)) * B c *
      ((R c).map (fun x => (x : ℚ)))ᵀ)
    (hB : ∀ c i j, B c i j ≠ 0 →
      w c + 1 + (i.val : ℤ) + (j.val : ℤ) ≤ padicValRat p (B c i j)) :
    BlockForm p w A := by
  let P : Matrix (Fin k) (ι × Fin n) ℤ := Matrix.of fun i j => L j.1 i j.2
  let Q : Matrix (ι × Fin n) (Fin k) ℤ := Matrix.of fun i j => R i.1 j i.2
  let H : Matrix (ι × Fin n) (ι × Fin n) ℚ :=
    Matrix.of fun i j => if i.1 = j.1 then B i.1 i.2 j.2 else 0
  have he (i : Fin k) (c : ι) (j : Fin n) :
      (P.map (fun x => (x : ℚ)) * H) i (c, j) =
        ((L c).map (fun x => (x : ℚ)) * B c) i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
    · simp [P, H, Matrix.mul_apply]
    · intro d _ hdc
      simp [H, hdc]
    · intro hc
      exact (hc (Finset.mem_univ c)).elim
  refine ⟨n, P, H, Q, ?_, ?_⟩
  · rw [hA]
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [he, Q, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply]
  · rintro ⟨a, i⟩ ⟨b, j⟩ hne
    by_cases hab : a = b
    · subst b
      refine ⟨rfl, ?_⟩
      simp only [H, Matrix.of_apply, if_pos (rfl : a = a)] at hne ⊢
      exact hB a i j hne
    · exact (hne (by simp [H, hab])).elim

end UniformOddZeta
