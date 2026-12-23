import RHRed.GIGAGP_E01.Spine.Fixed

/-!
# CX_GIGA_GP — fixed-scalar admission endpoint

This endpoint is deliberately parameterized by `Wstar`, the exact analytical
scalar family.  The caller must supply the project's authenticated definition
of that family.  No existential scalar returned by `gp_certificate` is
silently substituted for `Wstar`.

The fixed-row predicate is precisely the left-hand side of
`GPArithmetic.gp_fixed_iff`.  The native certificate predicate is its
right-hand side, including the reduced norm and prime-exponent table.

This file is source preparation only.  It has not been compiled or kernel
checked in this workspace.
-/

set_option autoImplicit false

namespace GPArithmetic

open Finset IntermediateField Module Real AdjoinSimple

noncomputable section

/-- The fixed-row, fixed-scalar admission predicate.  The row witnesses and
scalar are chosen before the reduced norm data and prime table. -/
def FixedScalarGIGAAdmission {Q : Parameters} (D : Data Q) (W : ℂ) : Prop :=
  ∃ (l nt : ℕ) (y : Fin l → D.rows),
    LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ l ∧
    D.GPIndexLe y nt
      (5 * D.rowDim * log (1 + D.b ^ 2) * D.budget) ∧
    W ≠ 0 ∧
    (∀ τ : ℂ ≃+* ℂ,
      ‖τ W‖ ≤ ‖τ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
    (∀ ι : PrimePadicIso,
      ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val))

/-- Full native GIGA certificate for the same prescribed scalar. -/
def NativeGIGACertificate {Q : Parameters} (D : Data Q) (W : ℂ) : Prop :=
  ∃ (l nt : ℕ) (y : Fin l → D.rows)
    (δ : ℝ)
    (s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ))
    (σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ)
    (a : ℤ) (b : ℕ) (κ : ℕ →₀ ℕ),
    LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ l ∧
    δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget ∧
    D.GPIndexLe y nt δ ∧
    W ≠ 0 ∧ IsAlgebraic ℚ W ∧
    (∀ τ : ℂ ≃+* ℂ,
      ‖τ W‖ ≤ ‖τ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
    (∀ ι : PrimePadicIso,
      ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val)) ∧
    (∀ j, j ∈ s) ∧
    (∀ j, σ j W = j (gen ℚ W)) ∧
    s.card = finrank ℚ ℚ⟮W⟯ ∧ 0 < s.card ∧
    b ≠ 0 ∧ Nat.Coprime a.natAbs b ∧
    (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ) ∧
    (∀ p ∈ κ.support, Nat.Prime p) ∧
    (∀ p : ℕ, p.Prime →
      κ p = ⌊(s.card : ℝ) * gpTableCost D nt p / log p⌋₊) ∧
    GIGA_GP b κ

/-- Exact admission schema for a prescribed analytical scalar family.

`Wstar` must be instantiated by the exact project definition, with all
normalizations and dependencies fixed independently of the certificate
witnesses. -/
def CX_GIGA_GP
    (Wstar : (Q : Parameters) → Data Q → ℂ) : Prop :=
  ∀ (Q : Parameters) (D : Data Q),
    FixedScalarGIGAAdmission D (Wstar Q D)

/-- Fixed-scalar admission is equivalent to the full native certificate.
This repackages the pinned source theorem `gp_fixed_iff`. -/
theorem fixedScalarGIGAAdmission_iff_nativeGIGACertificate
    {Q : Parameters} (D : Data Q) (W : ℂ) :
    FixedScalarGIGAAdmission D W ↔ NativeGIGACertificate D W := by
  unfold FixedScalarGIGAAdmission NativeGIGACertificate
  constructor
  · rintro ⟨l, nt, y, hfixed⟩
    exact ⟨l, nt, y, (gp_fixed_iff D y W).mp hfixed⟩
  · rintro ⟨l, nt, y, hcert⟩
    exact ⟨l, nt, y, (gp_fixed_iff D y W).mpr hcert⟩

/-- The global CX endpoint supplies a native certificate for the same
analytical scalar at every admissible Data instance. -/
theorem cx_giga_gp_nativeCertificate
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar)
    (Q : Parameters) (D : Data Q) :
    NativeGIGACertificate D (Wstar Q D) :=
  (fixedScalarGIGAAdmission_iff_nativeGIGACertificate D (Wstar Q D)).mp
    (hCX Q D)

end
end GPArithmetic
