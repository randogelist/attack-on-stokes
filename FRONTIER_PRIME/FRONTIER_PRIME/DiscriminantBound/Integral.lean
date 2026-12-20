import FRONTIER_PRIME.DegreeFactorization.RootFields

/-! Comparison with the discriminant of a rational basis of algebraic integers. -/

set_option autoImplicit false

namespace FrontierPrime.DB
open Module NumberField

/-- In an integral basis the coordinate matrix has integer entries.
Its nonzero determinant contributes an integer square to the discriminant. -/
theorem abs_discr_le {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ b : ℝ)| := by
  let e := b.indexEquiv (integralBasis K)
  let v := b.reindex e
  have hv : ∀ j, IsIntegral ℤ (v j) := by
    intro j
    change IsIntegral ℤ (b.reindex e j)
    rw [Basis.reindex_apply]
    exact hb _
  have hdet : IsIntegral ℤ ((integralBasis K).toMatrix v).det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 K := ⟨v j, (mem_integralClosure_iff ℤ K).mpr (hv j)⟩
    rw [Basis.toMatrix_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdet
  change (d : ℚ) = ((integralBasis K).toMatrix v).det at hd
  have hdisc : Algebra.discr ℚ b = (d : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    have hc := Algebra.discr_of_matrix_vecMul (integralBasis K)
      ((integralBasis K).toMatrix v)
    rw [Basis.toMatrix_map_vecMul, ← hd, ← NumberField.coe_discr] at hc
    unfold v at hc
    rw [Basis.coe_reindex, Algebra.discr_reindex] at hc
    exact hc
  have hd0 : d ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [hdisc, h]
    norm_num
  have hs : (1 : ℤ) ≤ d ^ 2 := by
    have hp : (0 : ℤ) < d ^ 2 := sq_pos_of_ne_zero hd0
    omega
  have hs' : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hs
  rw [hdisc]
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul,
    abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact le_mul_of_one_le_left (abs_nonneg _) hs'

end FrontierPrime.DB
