import OddZeta.Uniform10r3.Spine.MonomialStep

/-! Ordinary exponents give a row permutation of the transposed
Vandermonde matrix unless the alternant has a repeated row. -/
noncomputable section
namespace UniformOddZeta.Alternant

theorem norm_powers_det_zero {k : ℕ} (e : Fin k → ℕ) (z : Fin k → ℂ)
    (hn : ¬ Function.Injective e) : ‖(powers e z).det‖ = 0 := by
  apply norm_eq_zero.mpr
  by_contra hd
  apply hn
  intro i j hij
  by_contra hne
  apply hd
  apply Matrix.det_zero_of_row_eq hne
  funext b
  change z b ^ e i = z b ^ e j
  rw [hij]

theorem norm_powers_det_le_vandermonde {k : ℕ} (e : Fin k → ℕ) (z : Fin k → ℂ)
    (he : ∀ i, e i < k) :
    ‖(powers e z).det‖ ≤ ‖(Matrix.vandermonde z).det‖ := by
  by_cases hi : Function.Injective e
  · let f : Fin k → Fin k := fun i => ⟨e i, he i⟩
    have hf : Function.Injective f := by
      intro i j h
      apply hi
      exact congrArg Fin.val h
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have hmat : powers e z = (Matrix.vandermonde z).transpose.submatrix σ id := by
      rfl
    rw [hmat, Matrix.det_permute, Matrix.det_transpose]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  · rw [norm_powers_det_zero e z hi]
    exact norm_nonneg _

end UniformOddZeta.Alternant
