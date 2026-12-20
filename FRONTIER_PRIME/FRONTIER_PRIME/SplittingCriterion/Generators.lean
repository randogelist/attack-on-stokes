import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! Integral generators of the splitting field of the two binomials. -/

set_option autoImplicit false

namespace FrontierPrime.SC
open NumberField

theorem factors_split {K : Type} [Field K] [NumberField K] {m n : ℕ}
    [Polynomial.IsSplittingField ℚ K (kummerPolynomial m n)]
    (hm : 0 < m) (hn : 0 < n) :
    (Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).Splits ∧
    (Polynomial.X ^ n - Polynomial.C 1 : Polynomial K).Splits := by
  apply (Polynomial.splits_mul (Polynomial.X_pow_sub_C_ne_zero hm (2 : K))
    (Polynomial.X_pow_sub_C_ne_zero hn (1 : K))).mp
  simpa [kummerPolynomial] using
    (Polynomial.IsSplittingField.splits K (kummerPolynomial m n))

private theorem integral_power_root {K : Type} [Field K] [NumberField K]
    {x : K} {d : ℕ} (j : ℕ) (hd : 0 < d) (hx : x ^ d = (j : K)) :
    ∃ a : 𝓞 K, (a : K) = x ∧ a ^ d = (j : 𝓞 K) := by
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow hd
    rw [hx]
    exact isIntegral_natCast j
  let a : 𝓞 K := ⟨x, (mem_integralClosure_iff ℤ K).mpr hi⟩
  have ha : algebraMap (𝓞 K) K a = x := rfl
  refine ⟨a, ha, ?_⟩
  apply NumberField.RingOfIntegers.ext
  change algebraMap (𝓞 K) K (a ^ d) = algebraMap (𝓞 K) K (j : 𝓞 K)
  rw [map_pow, map_natCast, ha]
  exact hx

/-- Agreement on the two sets of integral roots determines a rational
automorphism, since their union generates the splitting field. -/
theorem automorphism_ext {K : Type} [Field K] [NumberField K] {m n : ℕ}
    [Polynomial.IsSplittingField ℚ K (kummerPolynomial m n)]
    (hm : 0 < m) (hn : 0 < n) (σ τ : K ≃ₐ[ℚ] K)
    (h₂ : ∀ a : 𝓞 K, a ^ m = 2 → σ (a : K) = τ (a : K))
    (h₁ : ∀ a : 𝓞 K, a ^ n = 1 → σ (a : K) = τ (a : K)) :
    σ = τ := by
  have heq : σ.toAlgHom = τ.toAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top
      (Polynomial.IsSplittingField.adjoin_rootSet K (kummerPolynomial m n)) ?_
    intro x hx
    change σ x = τ x
    have hroot : x ^ m = 2 ∨ x ^ n = 1 := by
      simpa [kummerPolynomial, mul_eq_zero, sub_eq_zero] using
        (Polynomial.aeval_eq_zero_of_mem_rootSet hx)
    rcases hroot with hm' | hn'
    · obtain ⟨a, ha, hpow⟩ := integral_power_root (x := x) 2 hm (by simpa using hm')
      rw [← ha]
      exact h₂ a (by simpa using hpow)
    · obtain ⟨a, ha, hpow⟩ := integral_power_root (x := x) 1 hn (by simpa using hn')
      rw [← ha]
      exact h₁ a (by simpa using hpow)
  exact AlgEquiv.coe_toAlgHom_injective heq

end FrontierPrime.SC
