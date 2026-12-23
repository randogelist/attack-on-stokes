import RHRed.GIGAGP_E01.CX_GIGA_GP

/-!
# Exact zero-defect consequence of CX_GIGA_GP

The native certificate already contains `GIGA_GP b κ`. By the existing
prime-factorization equivalence this says that every prime valuation of the
reduced denominator is covered by the table. Equivalently, the residual
denominator is exactly one.

This is an exact arithmetic corollary. It does not by itself identify an
M_URH digit statistic or a PLSI prime statistic.
-/

set_option autoImplicit false

namespace GPArithmetic

/-- A native fixed-scalar certificate forces its prescribed scalar to be
algebraic over Q. This is a mandatory compatibility test for the analytic
instantiation Wstar = A0 * Zplus. -/
theorem nativeGIGACertificate_algebraic
    {Q : Parameters} {D : Data Q} {W : ℂ}
    (hcert : NativeGIGACertificate D W) :
    IsAlgebraic ℚ W := by
  rcases hcert with ⟨l, nt, y, δ, s, σ, a, b, κ, hrest⟩
  rcases hrest with ⟨_, _, _, _, _, hAlg, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact hAlg

/-- CX therefore forces the prescribed analytical scalar to be algebraic
at every admissible Data instance. -/
theorem cx_giga_gp_algebraic
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar)
    (Q : Parameters) (D : Data Q) :
    IsAlgebraic ℚ (Wstar Q D) :=
  nativeGIGACertificate_algebraic (cx_giga_gp_nativeCertificate hCX Q D)

/-- A native fixed-scalar certificate has no residual denominator. -/
theorem nativeGIGACertificate_residual_eq_one
    {Q : Parameters} {D : Data Q} {W : ℂ}
    (hcert : NativeGIGACertificate D W) :
    ∃ b : ℕ, ∃ κ : ℕ →₀ ℕ,
      b ≠ 0 ∧
      (∀ p ∈ κ.support, Nat.Prime p) ∧
      GIGA_GP b κ ∧
      residual b κ = 1 := by
  rcases hcert with ⟨l, nt, y, δ, s, σ, a, b, κ, hrest⟩
  rcases hrest with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hb, _, _, hκ, _, hGIGA⟩
  exact ⟨b, κ, hb, hκ, hGIGA,
    (GIGA_GP_iff_residual_eq_one hb).mp hGIGA⟩

/-- Every prime valuation of the reduced denominator is covered by the
certificate's exact exponent table. -/
theorem nativeGIGACertificate_factorization_le_table
    {Q : Parameters} {D : Data Q} {W : ℂ}
    (hcert : NativeGIGACertificate D W) :
    ∃ b : ℕ, ∃ κ : ℕ →₀ ℕ,
      b ≠ 0 ∧
      (∀ p ∈ κ.support, Nat.Prime p) ∧
      (∀ p : ℕ, p.Prime → b.factorization p ≤ κ p) := by
  rcases hcert with ⟨l, nt, y, δ, s, σ, a, b, κ, hrest⟩
  rcases hrest with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hb, _, _, hκ, _, hGIGA⟩
  exact ⟨b, κ, hb, hκ, (GIGA_GP_iff hb hκ).mp hGIGA⟩

/-- The global CX endpoint supplies exact zero-defect certificates for
every prescribed Data instance and the same prescribed scalar. -/
theorem cx_giga_gp_residual_eq_one
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar)
    (Q : Parameters) (D : Data Q) :
    ∃ b : ℕ, ∃ κ : ℕ →₀ ℕ,
      b ≠ 0 ∧
      (∀ p ∈ κ.support, Nat.Prime p) ∧
      residual b κ = 1 := by
  obtain ⟨b, κ, hb, hκ, _hGIGA, hres⟩ :=
    nativeGIGACertificate_residual_eq_one
      (cx_giga_gp_nativeCertificate hCX Q D)
  exact ⟨b, κ, hb, hκ, hres⟩

end GPArithmetic
