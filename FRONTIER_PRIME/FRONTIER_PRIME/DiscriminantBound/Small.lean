import FRONTIER_PRIME.DegreeFactorization.RootFields

/-! A rational rescaling reduces the exponent of two modulo the
common power. The rescaled element remains integral. -/

namespace FrontierPrime.DB
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K]

private theorem small_of_power {y : K} {d r : ℕ} (hd : 0 < d) (hr : r < d)
    (hy : y ^ d = 2 ^ r) :
    IsIntegral ℤ y ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ y‖ ≤ 2 := by
  constructor
  · apply IsIntegral.of_pow hd
    rw [hy]
    have hi : IsIntegral ℤ (((2 : ℕ) ^ r : ℕ) : K) := isIntegral_natCast _
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hi
  · intro σ
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2) hd.ne').mp
    rw [← norm_pow, ← map_pow, hy, map_pow, map_ofNat, norm_pow, Complex.norm_two]
    exact pow_le_pow_right₀ (by norm_num) hr.le

theorem pow_mem_small_span {x : K} {d j : ℕ} (hd : 0 < d)
    (hx : x ^ d = 2 ^ j) :
    x ∈ Submodule.span ℚ {y : K | IsIntegral ℤ y ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ y‖ ≤ 2} := by
  let y := x / (2 : K) ^ (j / d)
  have hc : (2 : K) ^ (j / d) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hy : y ^ d = (2 : K) ^ (j % d) := by
    unfold y
    rw [div_pow, hx]
    apply (div_eq_iff (pow_ne_zero _ hc)).mpr
    rw [← pow_mul, Nat.mul_comm (j / d) d, ← pow_add, Nat.mod_add_div]
  have hmem : y ∈ Submodule.span ℚ {z : K | IsIntegral ℤ z ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ 2} :=
    Submodule.subset_span (small_of_power hd (Nat.mod_lt j hd) hy)
  have he : ((2 : ℚ) ^ (j / d)) • y = x := by
    rw [Algebra.smul_def, map_pow, map_ofNat]
    exact mul_div_cancel₀ _ hc
  have hv := Submodule.smul_mem _ ((2 : ℚ) ^ (j / d)) hmem
  rw [he] at hv
  exact hv

end FrontierPrime.DB
