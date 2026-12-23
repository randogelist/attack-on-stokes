import RHRed.GIGAGP_E01.CX_GIGA_GP
import RHRed.GIGAGP.Spine.FitFamily
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.main
import URHGIGAPreLean.NativeCertificateData
import URHGIGAPreLean.GPFitToIntrinsicFit

/-!
# Exact adapter from the fixed-scalar CX certificate to the frozen M_URH row

The native norm denominator, exponent table, embeddings and norm relation
are not copied into a second adapter record. They are extracted once from
the exact fixed-scalar CX witness by NativeCertificateData.nativeGIGADataOfCX.

The remaining fields are the genuinely separate fit-family, ramified-use,
auxiliary-polynomial and provider-row constructions.
-/

set_option autoImplicit false

noncomputable section

namespace URHGIGAPreLean

open GPArithmetic

/-- Fit and receiver data attached to the exact scalar certified by CX.
All denominator/norm/table data are obtained canonically from the same
native certificate, not duplicated as independent fields. -/
structure ActualGIGAFitAdapter
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar)
    (h : MURHEquivalence.Provider) (L j k : ℕ) where
  θ : PrimePadicIso → D.MFoldTwist
  /-- The fit-family structure is derived from this same GPFit witness. -/
  gpFit : D.GPFit θ
  J : Type
  t : Finset J
  u : J → RamifiedUse D
  A : Finset D.LiftIndex
  d : ℝ
  d_nonneg : 0 ≤ d
  e : ℕ → ℝ
  P : ℂ
  P_nonzero : P ≠ 0
  R : ℝ
  P_archimedean :
    ∀ τ : ℂ ≃+* ℂ, ‖τ P‖ ≤ exp R
  P_deficient :
    ∀ i : PrimePadicIso,
      i.1.val ∈
        ( (nativeGIGADataOfCX hCX Q D).b.factorization -
          (nativeGIGADataOfCX hCX Q D).κ ).support →
        ‖i.2 P‖ ≤ 1
  P_complementary :
    ∀ i : PrimePadicIso,
      i.1.val ∉
        ( (nativeGIGADataOfCX hCX Q D).b.factorization -
          (nativeGIGADataOfCX hCX Q D).κ ).support →
        ‖i.2 P‖ ≤ ‖i.2 (inverseProduct θ t u i)‖ ^ 2
  W_row :
    ∀ i : PrimePadicIso,
      i.1.val ∈
        ( (nativeGIGADataOfCX hCX Q D).b.factorization -
          (nativeGIGADataOfCX hCX Q D).κ ).support →
        ‖i.2 (Wstar Q D)‖ ≤
          ‖i.2 (inverseProduct θ t u i)‖ *
            exp (2 * e i.1.val + projectionCost fit A d i.1.val)

/-- The adapter uses exactly the reduced denominator and exponent table
from the fixed-scalar native CX certificate. -/
theorem actualGIGAFitAdapter_residual_eq_one
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {h : MURHEquivalence.Provider} {L j k : ℕ}
    (hCX : CX_GIGA_GP Wstar)
    (_B : ActualGIGAFitAdapter hCX h L j k) :
    residual (nativeGIGADataOfCX hCX Q D).b
      (nativeGIGADataOfCX hCX Q D).κ = 1 := by
  exact (GIGA_GP_iff_residual_eq_one
    (nativeGIGADataOfCX hCX Q D).denominator_pos)
      (nativeGIGADataOfCX hCX Q D).exact_GIGA

/-- Reuse the existing GIGA fit-deficiency theorem. The denominator, table,
conjugate embeddings and norm relation all come from one certificate. -/
theorem actualGIGAFitAdapter_residual_bound
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {h : MURHEquivalence.Provider} {L j k : ℕ}
    (hCX : CX_GIGA_GP Wstar)
    (B : ActualGIGAFitAdapter hCX h L j k) :
    log (residual (nativeGIGADataOfCX hCX Q D).b
        (nativeGIGADataOfCX hCX Q D).κ : ℝ) /
        ((nativeGIGADataOfCX hCX Q D).s.card : ℝ) ≤
      inverseCost B.t B.u + B.R / 2 +
      (∑ p ∈ ((nativeGIGADataOfCX hCX Q D).b.factorization -
        (nativeGIGADataOfCX hCX Q D).κ).support,
        correction (nativeGIGADataOfCX hCX Q D).s.card
          B.e (nativeGIGADataOfCX hCX Q D).κ p) +
      B.d * ((B.A.card : ℝ) * D.B₀) := by
  let N := nativeGIGADataOfCX hCX Q D
  simpa [N] using
    (GPArithmetic.fit_deficiency_bound
      (D := D) (gpFit_to_isFitFamily D B.gpFit) B.t B.u B.A B.d B.d_nonneg
      N.s N.σ N.degree_pos B.e
      N.denominator_pos N.prime_support N.reduced N.norm_relation
      B.P_nonzero B.P_archimedean B.P_deficient B.P_complementary B.W_row)

/-- The actual provider integrated-potential target remains a separate
comparison; it is not implied by the fit-deficiency theorem alone. -/
def IntegratedPotentialControlled
    {Q : Parameters} {D : Data Q}
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {hCX : CX_GIGA_GP Wstar}
    {h : MURHEquivalence.Provider} {L j k : ℕ}
    (B : ActualGIGAFitAdapter hCX h L j k) : Prop :=
  MURHEquivalence.IntegratedPotential h L j k ≤ 200 * (k : ℚ) ^ 3

end URHGIGAPreLean
