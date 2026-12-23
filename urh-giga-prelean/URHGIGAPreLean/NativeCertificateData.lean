import RHRed.GIGAGP_E01.CX_GIGA_GP
import RHRed.GIGAGP_E01.Spine.Index

/-!
# Projection of the exact fixed-scalar native certificate

This module exposes the fields already present in NativeGIGACertificate
without changing their quantifier order or substituting a second witness.

The useful local estimate is the exact E01 split:
  gpTableCost = 2 * gpIndex + gpProjection.
The table floor is the floor of that same sum. The Index endpoint
gp_floor_split separates the integer index part from the nonnegative
projection part.

This is source-level extraction only. It does not construct an M_URH
provider, a GIGA fit family for the M_URH rows, or the scalar identity
between Wstar and an integrated M_URH potential.
-/

set_option autoImplicit false

namespace GPArithmetic

variable {Q : Parameters}

/-- All native certificate data for the exact prescribed scalar. -/
structure NativeGIGAData {Q : Parameters} (D : Data Q) (W : ℂ) where
  l nt : ℕ
  y : Fin l → D.rows
  δ : ℝ
  s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)
  σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ
  a : ℤ
  b : ℕ
  κ : ℕ →₀ ℕ
  independent : LinearIndependent ℂ y
  dimension : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l
  index_budget : δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget
  index_data : D.GPIndexLe y nt δ
  nonzero : W ≠ 0
  algebraic : IsAlgebraic ℚ W
  archimedean :
    ∀ τ : ℂ ≃+* ℂ,
      ‖τ W‖ ≤ ‖τ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)
  local :
    ∀ i : PrimePadicIso, ‖i.2 W‖ ≤ exp (gpTableCost D nt i.1.val)
  embeddings : ∀ j, j ∈ s
  embedding_value : ∀ j, σ j W = j (gen ℚ W)
  degree : s.card = finrank ℚ ℚ⟮W⟯
  degree_pos : 0 < s.card
  denominator_pos : b ≠ 0
  reduced : Nat.Coprime a.natAbs b
  norm_relation : (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ)
  prime_support : ∀ p ∈ κ.support, Nat.Prime p
  table_floor :
    ∀ p : ℕ, p.Prime →
      κ p = ⌊(s.card : ℝ) * gpTableCost D nt p / log p⌋₊
  exact_GIGA : GIGA_GP b κ

/-- Extract every field from the same native certificate witness. -/
def nativeGIGADataOfCertificate
    {Q : Parameters} {D : Data Q} {W : ℂ}
    (h : NativeGIGACertificate D W) : NativeGIGAData D W := by
  rcases h with
    ⟨l, nt, y, δ, s, σ, a, b, κ,
      hi, hdim, hδ, hI, hW, hAlg, harch, hlocal,
      hs, hσ, hcard, hcardpos, hb, hcop, hnorm, hκ, hfloor, hGIGA⟩
  exact
    { l := l, nt := nt, y := y, δ := δ, s := s, σ := σ, a := a, b := b, κ := κ
      independent := hi, dimension := hdim, index_budget := hδ, index_data := hI
      nonzero := hW, algebraic := hAlg, archimedean := harch, local := hlocal
      embeddings := hs, embedding_value := hσ, degree := hcard, degree_pos := hcardpos
      denominator_pos := hb, reduced := hcop, norm_relation := hnorm
      prime_support := hκ, table_floor := hfloor, exact_GIGA := hGIGA }

/-- CX supplies the complete data object for the same prescribed scalar. -/
def nativeGIGADataOfCX
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar) (Q : Parameters) (D : Data Q) :
    NativeGIGAData D (Wstar Q D) :=
  nativeGIGADataOfCertificate (cx_giga_gp_nativeCertificate hCX Q D)

/-- The local bound's exponent is exactly the sum of the index and
projection contributions used by E01. -/
theorem gpTableCost_split (D : Data Q) (nt p : ℕ) :
    gpTableCost D nt p =
      2 * D.gpIndex nt p + gpProjection D p := rfl

/-- The native certificate's exact table floor at every prime. -/
theorem nativeGIGA_table_floor
    {Q : Parameters} {D : Data Q} {W : ℂ}
    (N : NativeGIGAData D W) (p : ℕ) (hp : p.Prime) :
    N.κ p =
      ⌊(N.s.card : ℝ) *
        (2 * D.gpIndex N.nt p + gpProjection D p) / log p⌋₊ := by
  rw [← gpTableCost_split]
  exact N.table_floor p hp

/-- The exact CX certificate supplies the exponential cost part of the
GIGA fit row estimate once the chosen fit-family projection witness is
identified with the E01 projection term. This theorem does not include the
additional inverseProduct norm factor required by `fit_deficiency_bound`;
that factor must be supplied by the common GPFit inverse witnesses. -/
theorem nativeGIGA_local_fits_fit_row
    {Q : Parameters} {D : Data Q} {W : ℂ}
    {θ : PrimePadicIso → D.MFoldTwist}
    (N : NativeGIGAData D W)
    (o : D.IsFitFamily θ) (A : Finset D.LiftIndex) (d : ℝ)
    (hproj : ∀ p : ℕ, projectionCost o A d p = gpProjection D p)
    (i : PrimePadicIso) :
    ‖i.2 W‖ ≤ exp
      (2 * D.gpIndex N.nt i.1.val + projectionCost o A d i.1.val) := by
  rw [hproj]
  simpa only [gpTableCost_split] using N.local i

/-- The exact CX certificate supplies a pointwise local bound with the
correct exponential cost. The full fit-deficiency row comparison still
requires the inverseProduct norm factor and same-witness identification. -/
theorem nativeGIGA_local_bound
    {Q : Parameters} {D : Data Q} {W : ℂ}
    (N : NativeGIGAData D W) (i : PrimePadicIso) :
    ‖i.2 W‖ ≤ exp
      (2 * D.gpIndex N.nt i.1.val + gpProjection D i.1.val) := by
  simpa only [gpTableCost_split] using N.local i

end GPArithmetic
