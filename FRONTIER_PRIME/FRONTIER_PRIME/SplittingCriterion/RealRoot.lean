import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! A choice of radical fixed by complex conjugation. -/

set_option autoImplicit false

namespace FrontierPrime.SC
open NumberField
open scoped ComplexConjugate

/-- In a complex embedding, choose the positive real root of the binomial.
The induced conjugation fixes this root and inverts every root of unity
of order dividing `m`. -/
theorem real_conjugation (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {m : ℕ}
    (hm : 0 < m) (hs : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).Splits) :
    ∃ (a : K) (τ : K ≃ₐ[ℚ] K), a ^ m = 2 ∧ τ a = a ∧
      ∀ z : K, z ^ m = 1 → τ z = z⁻¹ := by
  let e : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) : K →ₐ[ℚ] ℂ).toRingHom
  have he2 : e 2 = 2 := by rw [map_ofNat]
  let r : ℝ := (2 : ℝ) ^ ((m : ℝ)⁻¹)
  have hr : r ^ m = 2 := Real.rpow_inv_natCast_pow (by norm_num) hm.ne'
  have hc : (r : ℂ) ^ m = 2 := by
    rw [← Complex.ofReal_pow, hr]
    norm_num
  have hroot : ((Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).map e).IsRoot
      (r : ℂ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      he2, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hc, sub_self]
  obtain ⟨a, ha⟩ :=
    hs.mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero hm (2 : K)) hroot
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    e (ComplexEmbedding.conjugate e) (by ext <;> simp)
  have hcj (z : K) : e (σ.symm z) = conj (e z) := RingHom.congr_fun hσ z
  refine ⟨a, σ.symm, e.injective ?_, e.injective ?_, ?_⟩
  · rw [map_pow, ha, hc, he2]
  · rw [hcj, ha, Complex.conj_ofReal]
  · intro z hz
    have hu : (e z) ^ m = 1 := by rw [← map_pow, hz, map_one]
    have hn := Complex.norm_eq_one_of_pow_eq_one hu hm.ne'
    apply e.injective
    rw [hcj, map_inv₀, Complex.inv_eq_conj hn]

end FrontierPrime.SC
