import FRONTIER_PRIME.SplittingCriterion.Degree

/-! Complex conjugation and corrections fixing all roots of unity. -/

set_option autoImplicit false

namespace FrontierPrime.DF
open NumberField
open scoped ComplexConjugate

/-- Choose the positive radical in one embedding and restrict conjugation
from that embedding. The same automorphism inverts roots of every order. -/
theorem reflection {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {m : ℕ}
    (hm : 0 < m) (hs : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).Splits) :
    ∃ (a : K) (τ : K ≃ₐ[ℚ] K), a ^ m = 2 ∧ τ a = a ∧
      ∀ (k : ℕ), 0 < k → ∀ u : K, u ^ k = 1 → τ u = u⁻¹ := by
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
  · intro k hk u hu
    have hp : (e u) ^ k = 1 := by rw [← map_pow, hu, map_one]
    have hn := Complex.norm_eq_one_of_pow_eq_one hp hk.ne'
    apply e.injective
    rw [hcj, map_inv₀, Complex.inv_eq_conj hn]

/-- Squaring is bijective on roots of odd order. At even order its
image consists of the roots whose half-power is one. -/
theorem square_preimage {K : Type} [Field K] [NumberField K] {m : ℕ}
    (hm : 0 < m) (hs : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).Splits)
    (x : K) (hx : x ^ m = 1) (half : 2 ∣ m → x ^ (m / 2) = 1) :
    ∃ y : K, y ^ m = 1 ∧ y ^ 2 = x := by
  by_cases he : 2 ∣ m
  · have hm2 : 2 ≤ m := Nat.le_of_dvd hm he
    letI : NeZero (m / 2) := ⟨by omega⟩
    obtain ⟨z, hz⟩ := SC.primitive_of_radical_split hm hs
    have hz2 : IsPrimitiveRoot (z ^ 2) (m / 2) :=
      hz.pow_of_dvd (by decide : (2 : ℕ) ≠ 0) he
    obtain ⟨j, _, hj⟩ := hz2.eq_pow_of_pow_eq_one (half he)
    refine ⟨z ^ j, ?_, ?_⟩
    · rw [← pow_mul, Nat.mul_comm j m, pow_mul, hz.pow_eq_one, one_pow]
    · rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
      exact hj
  · have hmod : m % 2 ≠ 0 := fun h => he (Nat.dvd_of_mod_eq_zero h)
    refine ⟨x ^ (m / 2 + 1), ?_, ?_⟩
    · rw [← pow_mul, Nat.mul_comm (m / 2 + 1) m, pow_mul, hx, one_pow]
    · rw [← pow_mul, show (m / 2 + 1) * 2 = m + 1 by omega, pow_succ, hx, one_mul]

/-- Every square among the m-th roots of unity acts on the radical by
an automorphism fixing all roots of unity in the field. -/
theorem square_correction {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {m : ℕ}
    (hm : 0 < m) (a : K) (ha : a ^ m = 2) (τ : K ≃ₐ[ℚ] K)
    (ht : τ a = a)
    (hi : ∀ (k : ℕ), 0 < k → ∀ u : K, u ^ k = 1 → τ u = u⁻¹)
    (hs : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).Splits)
    (x : K) (hx : x ^ m = 1) (half : 2 ∣ m → x ^ (m / 2) = 1) :
    ∃ ρ : K ≃ₐ[ℚ] K, ρ a = x * a ∧ ∀ (k : ℕ), 0 < k → ∀ u : K, u ^ k = 1 → ρ u = u := by
  obtain ⟨y, hy, hy2⟩ := square_preimage hm hs x hx half
  have hb : (y * a) ^ m = 2 := by rw [mul_pow, hy, one_mul, ha]
  obtain ⟨σ, hσ⟩ := SC.radical_transitive hm ha hb
  refine ⟨((τ.trans σ.symm).trans τ).trans σ, ?_, ?_⟩
  · change σ (τ (σ.symm (τ a))) = x * a
    have h2 : (2 : K) ≠ 0 := by norm_num
    have hna : a ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact h2 ha.symm
    have hsa : σ a ≠ 0 := by
      intro h
      exact hna (σ.injective (h.trans (map_zero σ).symm))
    have hu : (σ.symm a / a) ^ m = 1 := by
      rw [div_pow, ← map_pow, ha, map_ofNat, div_self h2]
    have htau := hi m hm _ hu
    rw [map_div₀, ht, inv_div] at htau
    have hratio : σ (τ (σ.symm a)) / σ a = σ a / a := by
      simpa only [map_div₀, σ.apply_symm_apply] using congrArg σ htau
    rw [ht]
    apply mul_right_cancel₀ hna
    calc
      σ (τ (σ.symm a)) * a = σ a * σ a := (div_eq_div_iff hsa hna).mp hratio
      _ = x * a * a := by rw [← pow_two, hσ, mul_pow, hy2, pow_two, mul_assoc]
  · intro k hk u hu
    change σ (τ (σ.symm (τ u))) = u
    have hv : (σ.symm (τ u)) ^ k = 1 := by
      rw [← map_pow, ← map_pow, hu, map_one, map_one]
    rw [hi k hk _ hv, map_inv₀, σ.apply_symm_apply, hi k hk _ hu, inv_inv]

end FrontierPrime.DF
