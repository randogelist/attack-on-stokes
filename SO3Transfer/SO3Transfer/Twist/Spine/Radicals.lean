import Mathlib

/-!
For a fixed number field, only finitely many distinct primes admit a
given nonintegral power in that field. We compare the embedding ratios
of two putative radicals. The only valuation used is on ℚ.
-/

namespace SO3Transfer.Twist

set_option autoImplicit false

/-- Two roots of a monic quadratic with coefficients in K can be separated
over K when their n-th powers differ and the first power lies in K. -/
theorem mem_of_sum_and_powers (K : IntermediateField ℚ ℂ) {x y : ℂ} (n : ℕ)
    (hs : x + y ∈ K) (hm : x * y ∈ K) (hx : x ^ n ∈ K)
    (hne : x ^ n ≠ y ^ n) : x ∈ K := by
  have affine : ∀ m : ℕ, ∃ A B : ℂ, A ∈ K ∧ B ∈ K ∧
      x ^ m = A * x + B ∧ y ^ m = A * y + B := by
    intro m
    induction m with
    | zero => exact ⟨0, 1, K.zero_mem, K.one_mem, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨A, B, hA, hB, h1, h2⟩ := ih
      refine ⟨A * (x + y) + B, -(A * (x * y)),
        K.add_mem (K.mul_mem hA hs) hB, K.neg_mem (K.mul_mem hA hm), ?_, ?_⟩
      · rw [pow_succ, h1]
        ring
      · rw [pow_succ, h2]
        ring
  obtain ⟨A, B, hA, hB, h1, h2⟩ := affine n
  have h0 : A ≠ 0 := by
    intro ha
    apply hne
    rw [h1, h2, ha, zero_mul, zero_mul]
  have hdiv : (x ^ n - B) / A = x := by
    rw [div_eq_iff h0, h1]
    ring
  have hmem := K.div_mem (K.sub_mem hx hB) hA
  rw [hdiv] at hmem
  exact hmem

private theorem rational_of_constant_embeddings {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] (x : K) (z : ℂ)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, σ x = z) : ∃ r : ℚ, algebraMap ℚ ℂ r = z := by
  classical
  letI : Nonempty (K →ₐ[ℚ] ℂ) := ⟨K.val⟩
  have hn : (Fintype.card (K →ₐ[ℚ] ℂ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  refine ⟨Algebra.trace ℚ K x / (Fintype.card (K →ₐ[ℚ] ℂ) : ℚ), ?_⟩
  rw [map_div₀, map_natCast, div_eq_iff hn, trace_eq_sum_embeddings ℂ (x := x)]
  calc
    _ = ∑ _σ : K →ₐ[ℚ] ℂ, z := Finset.sum_congr rfl fun σ _ => h σ
    _ = z * (Fintype.card (K →ₐ[ℚ] ℂ) : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem ratio_forces_divisibility {p q n : ℕ} {a : ℤ} (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (r : ℚ)
    (h : r ^ n = (p : ℚ) ^ a / (q : ℚ) ^ a) : (n : ℤ) ∣ a := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have he := congrArg (padicValRat p) h
  rw [padicValRat.pow, padicValRat.div (zpow_ne_zero a hp0) (zpow_ne_zero a hq0),
    padicValRat.zpow, padicValRat.zpow, padicValRat.self hp.one_lt,
    padicValRat.of_nat, padicValNat_primes hne, Nat.cast_zero, mul_one, mul_zero, sub_zero] at he
  exact ⟨padicValRat p r, he.symm⟩

/-- No fixed nonintegral rational exponent gives radicals in one number
field for infinitely many primes. The numerator may be negative. -/
theorem finite_prime_power_roots (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (n : ℕ) (hn : 0 < n) (a : ℤ) (ha : ¬ (n : ℤ) ∣ a) :
    {p : ℕ | p.Prime ∧ ∃ x : ℂ, x ∈ K ∧ x ^ n = (p : ℂ) ^ a}.Finite := by
  classical
  let S := {p : ℕ | p.Prime ∧ ∃ x : ℂ, x ∈ K ∧ x ^ n = (p : ℂ) ^ a}
  have ex : ∀ p : S, ∃ x : K, x ^ n = (p.val : K) ^ a := by
    intro p
    obtain ⟨z, hz, h⟩ := p.property.2
    refine ⟨⟨z, hz⟩, K.val.injective ?_⟩
    rw [map_pow, map_zpow₀, map_natCast]
    exact h
  choose x hx using ex
  have hs (p : S) (σ : K →ₐ[ℚ] ℂ) : σ (x p) ^ n = (p.val : ℂ) ^ a := by
    rw [← map_pow, hx, map_zpow₀, map_natCast]
  have hp0 (p : S) : (p.val : ℂ) ^ a ≠ 0 :=
    zpow_ne_zero a (Nat.cast_ne_zero.mpr p.property.1.ne_zero)
  have hnz (p : S) (σ : K →ₐ[ℚ] ℂ) : σ (x p) ≠ 0 := by
    intro hz
    have e := hs p σ
    rw [hz, zero_pow hn.ne'] at e
    exact hp0 p e.symm
  -- Any one embedding provides a common denominator for all profiles.
  -- Keep it at the same AlgHom type as the variable embedding σ.
  obtain ⟨τ⟩ : Nonempty (K →ₐ[ℚ] ℂ) := ⟨K.val⟩
  let ratios : S → (K →ₐ[ℚ] ℂ) → ↥(Polynomial.nthRootsFinset n (1 : ℂ)) :=
    fun p σ => ⟨σ (x p) / τ (x p), by
      apply (Polynomial.mem_nthRootsFinset hn (1 : ℂ)).mpr
      rw [div_pow, hs p σ, hs p τ, div_self (hp0 p)]⟩
  have hinj : Function.Injective ratios := by
    intro p q e
    have same (σ : K →ₐ[ℚ] ℂ) :
        σ (x p / x q) = τ (x p) / τ (x q) := by
      have h : σ (x p) / τ (x p) = σ (x q) / τ (x q) :=
        congrArg Subtype.val (congrFun e σ)
      rw [map_div₀]
      apply (div_eq_div_iff (hnz q σ) (hnz q τ)).mpr
      exact ((div_eq_div_iff (hnz p τ) (hnz q τ)).mp h).trans (mul_comm _ _)
    obtain ⟨r, hr⟩ := rational_of_constant_embeddings (K := K) (x p / x q) _ same
    apply Subtype.ext
    by_contra hne
    apply ha
    apply ratio_forces_divisibility p.property.1 q.property.1 hne r
    apply (algebraMap ℚ ℂ).injective
    rw [map_pow, hr, div_pow, hs p τ, hs q τ]
    simp only [map_div₀, map_zpow₀, map_natCast]
  exact Set.finite_coe_iff.mp (Finite.of_injective ratios hinj)

end SO3Transfer.Twist
