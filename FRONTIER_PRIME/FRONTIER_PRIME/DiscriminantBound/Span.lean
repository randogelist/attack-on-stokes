import FRONTIER_PRIME.DiscriminantBound.Small

/-! Products of the generating roots span the splitting field. Raising any
such product to the common exponent m n gives a nonnegative power of two. -/

set_option autoImplicit false

namespace FrontierPrime.DB

private theorem product_pow {K : Type} [Field K] [NumberField K] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {x : K}
    (hx : x ∈ Submonoid.closure ((kummerPolynomial m n).rootSet K : Set K)) :
    ∃ j : ℕ, x ^ (m * n) = 2 ^ j := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases (DF.mem_kummer_roots hm hn y).mp hy with h | h
    · exact ⟨n, by rw [pow_mul, h]⟩
    · exact ⟨0, by rw [Nat.mul_comm m n, pow_mul, h, one_pow, pow_zero]⟩
  | one => exact ⟨0, by rw [one_pow, pow_zero]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := hz
    exact ⟨i + j, by rw [mul_pow, hi, hj, pow_add]⟩

theorem span_small {K : Type} [Field K] [NumberField K] {m n : ℕ}
    [Polynomial.IsSplittingField ℚ K (kummerPolynomial m n)]
    (hm : 0 < m) (hn : 0 < n) :
    Submodule.span ℚ {x : K | IsIntegral ℤ x ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 2} = ⊤ := by
  apply top_unique
  change (⊤ : Subalgebra ℚ K).toSubmodule ≤ _
  rw [← Polynomial.IsSplittingField.adjoin_rootSet K (kummerPolynomial m n),
    Algebra.adjoin_eq_span]
  refine Submodule.span_le.mpr ?_
  intro x hx
  obtain ⟨j, hj⟩ := product_pow hm hn (x := x) hx
  exact pow_mem_small_span (Nat.mul_pos hm hn) hj

end FrontierPrime.DB
