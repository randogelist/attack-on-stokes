import FRONTIER_PRIME.EffectiveSplitting.Inputs

namespace FrontierPrime.SC
set_option autoImplicit false

/-- Inversion on the m-th roots of unity lets us square the ratio of
two conjugates of a while fixing the given root of unity z. -/
theorem square_move {K : Type} [Field K] [NumberField K] {m : ℕ} (hm : 0 < m)
    (a z : K) (ha : a ^ m = 2) (hz : z ^ m = 1) (τ : K ≃ₐ[ℚ] K)
    (ht : τ a = a) (hi : ∀ u : K, u ^ m = 1 → τ u = u⁻¹)
    (σ : K ≃ₐ[ℚ] K) :
    ∃ ρ : K ≃ₐ[ℚ] K, ρ z = z ∧ ρ a * a = (σ a) ^ 2 := by
  refine ⟨((τ.trans σ.symm).trans τ).trans σ, ?_, ?_⟩
  · change σ (τ (σ.symm (τ z))) = z
    have hu : (σ.symm (τ z)) ^ m = 1 := by
      rw [← map_pow, ← map_pow, hz, map_one, map_one]
    rw [hi _ hu, map_inv₀, σ.apply_symm_apply, hi _ hz, inv_inv]
  · change σ (τ (σ.symm (τ a))) * a = (σ a) ^ 2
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
    have htau := hi _ hu
    rw [map_div₀, ht, inv_div] at htau
    have hratio : σ (τ (σ.symm a)) / σ a = σ a / a := by
      simpa only [map_div₀, σ.apply_symm_apply] using congrArg σ htau
    rw [ht, pow_two]
    exact (div_eq_div_iff hsa hna).mp hratio

end FrontierPrime.SC
