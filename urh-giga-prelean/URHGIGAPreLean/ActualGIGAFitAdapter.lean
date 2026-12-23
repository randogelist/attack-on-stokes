import RHRed.GIGAGP_E01.CX_GIGA_GP
import RHRed.GIGAGP.Spine.FitFamily
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.main

/-!
# Exact adapter contract: fixed-scalar GIGA fit data for the frozen M_URH row

This file packages the exact hypotheses consumed by
GPArithmetic.fit_deficiency_bound. It does not construct those hypotheses.

The scalar field W is required to equal the prescribed CX scalar Wstar Q D.
The same W is used in the full conjugate-product relation and every local
row estimate. This prevents substitution of the separate dyadic receiver
encoding scalar.

The resulting residual budget is exposed for subsequent comparison with the
actual M_URH integrated potential. No such comparison is asserted here.
-/

set_option autoImplicit false

noncomputable section

namespace URHGIGAPreLean

open GPArithmetic

/-- All data required by the existing GIGA fit-deficiency theorem, tied to
one prescribed CX scalar and one frozen M_URH provider row. -/
structure ActualGIGAFitAdapter
    {Q : Parameters} (D : Data Q)
    (Wstar : (Q : Parameters) → Data Q → ℂ)
    (h : MURHEquivalence.Provider) (L j k : ℕ) where
  W : ℂ
  scalar_eq : W = Wstar Q D
  θ : PrimePadicIso → D.MFoldTwist
  fit : D.IsFitFamily θ
  J : Type
  t : Finset J
  u : J → RamifiedUse D
  A : Finset D.LiftIndex
  d : ℝ
  d_nonneg : 0 ≤ d
  s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)
  σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ
  s_nonempty : 0 < s.card
  e : ℕ → ℝ
  a : ℤ
  b : ℕ
  κ : ℕ →₀ ℕ
  /-- Explicit same-denominator/table compatibility with the native CX
  certificate. This is not inferred merely from existence of another
  certificate table. -/
  native_table_compatibility : GIGA_GP b κ
  b_nonzero : b ≠ 0
  κ_prime : ∀ p ∈ κ.support, Nat.Prime p
  numerator_coprime : Nat.Coprime a.natAbs b
  norm_relation :
    (∏ j' ∈ s, σ j' W) * (b : ℂ) = (a : ℂ)
  P : ℂ
  P_nonzero : P ≠ 0
  R : ℝ
  P_archimedean :
    ∀ τ : ℂ ≃+* ℂ, ‖τ P‖ ≤ exp R
  P_deficient :
    ∀ i : PrimePadicIso,
      i.1.val ∈ (b.factorization - κ).support → ‖i.2 P‖ ≤ 1
  P_complementary :
    ∀ i : PrimePadicIso,
      i.1.val ∉ (b.factorization - κ).support →
        ‖i.2 P‖ ≤ ‖i.2 (inverseProduct θ t u i)‖ ^ 2
  W_row :
    ∀ i : PrimePadicIso,
      i.1.val ∈ (b.factorization - κ).support →
        ‖i.2 W‖ ≤ ‖i.2 (inverseProduct θ t u i)‖ *
          exp (2 * e i.1.val + projectionCost fit A d i.1.val)

/-- Reuse the existing GIGA theorem without rebuilding its local-height,
prime-support, or projection arguments. The scalar is exactly Wstar Q D. -/
theorem actualGIGAFitAdapter_residual_bound
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {h : MURHEquivalence.Provider} {L j k : ℕ}
    (B : ActualGIGAFitAdapter D Wstar h L j k) :
    log (residual B.b B.κ : ℝ) / (B.s.card : ℝ) ≤
      inverseCost B.t B.u + B.R / 2 +
      (∑ p ∈ (B.b.factorization - B.κ).support,
        correction B.s.card B.e B.κ p) +
      B.d * ((B.A.card : ℝ) * D.B₀) := by
  simpa using
    (GPArithmetic.fit_deficiency_bound
      (D := D) B.fit B.t B.u B.A B.d B.d_nonneg
      B.s B.σ B.s_nonempty B.e
      B.b_nonzero B.κ_prime B.numerator_coprime B.norm_relation
      B.P_nonzero B.P_archimedean B.P_deficient B.P_complementary B.W_row)

/-- The fit adapter's own denominator/table has exact zero residual. This
uses its explicit native-table compatibility field, so it cannot silently
borrow the table from a different existential certificate. -/
theorem actualGIGAFitAdapter_residual_eq_one
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {h : MURHEquivalence.Provider} {L j k : ℕ}
    (B : ActualGIGAFitAdapter D Wstar h L j k) :
    residual B.b B.κ = 1 :=
  (GIGA_GP_iff_residual_eq_one B.b_nonzero).mp
    B.native_table_compatibility

/-- A CX certificate supplies the native certificate for the exact scalar
used by the adapter. This is the only use of CX in this adapter layer. -/
theorem actualGIGAFitAdapter_has_native_certificate
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {h : MURHEquivalence.Provider} {L j k : ℕ}
    (hCX : CX_GIGA_GP Wstar)
    (B : ActualGIGAFitAdapter D Wstar h L j k) :
    NativeGIGACertificate D B.W := by
  rw [B.scalar_eq]
  exact cx_giga_gp_nativeCertificate hCX Q D

/-- Explicit missing comparison: the GIGA residual budget must dominate the
frozen M_URH integrated potential. It is deliberately stated as an open
obligation, not supplied by the adapter theorem. -/
def IntegratedPotentialControlled
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {h : MURHEquivalence.Provider} {L j k : ℕ}
    (B : ActualGIGAFitAdapter D Wstar h L j k) : Prop :=
  MURHEquivalence.IntegratedPotential h L j k ≤ 200 * (k : ℚ) ^ 3

end URHGIGAPreLean
