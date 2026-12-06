import OddZetaConditional.Zeta3Native.AHVREnvelope
import OddZetaConditional.Zeta3Native.ArithmeticInput

/-!
# Literal principal AHVR arithmetic equals Mathlib Chebyshev psi

The definition-only source `ArithmeticInput` preserves the finite `psiSum`, `psiError`, and
`RawCharacterEstimate` definitions from AHVRPNT at
`03d04eadf1a3f54943ee2020a54492f552deaab7`. Its `twistCoeff` is the literal
character-times-von-Mangoldt definition shared with the preserved sharp donor.

This module proves the finite identifications and a conditional envelope
adapter. It declares no axiom and does not invoke NativeArithmetic's standing
`principalRawCharacterEstimate` axiom, or the sharp donor's standing theorem.
The project assembly supplies whichever authorized raw estimate it selects.

The zero term is included: at modulus one every residue is the unit one,
and `Chebyshev.psi_eq_sum_Icc` already accounts for von Mangoldt at zero.
No asymptotic arithmetic identification is assumed here.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology
open AttackOnZeta.Zeta3Framework.NativeArithmetic

namespace Zeta3Native

/-- At modulus one the actual twist is the embedded real von Mangoldt coefficient. -/
theorem principal_twistCoeff_eq_vonMangoldt (n : ℕ) :
    LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff
        (1 : DirichletCharacter ℂ 1) n =
      (ArithmeticFunction.vonMangoldt n : ℂ) := by
  unfold LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff
  rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul]

/-- Exact finite-sum identification, valid for every real cutoff. -/
theorem principal_psiSum_eq (x : ℝ) :
    psiSum (1 : DirichletCharacter ℂ 1) x = (Chebyshev.psi x : ℂ) := by
  unfold psiSum
  rw [Chebyshev.psi_eq_sum_Icc]
  simp only [principal_twistCoeff_eq_vonMangoldt]
  norm_cast

/-- Exact centered-error identification; the principal correction is exactly `x`. -/
theorem principal_psiError_eq (x : ℝ) :
    psiError (1 : DirichletCharacter ℂ 1) x =
      ((Chebyshev.psi x - x : ℝ) : ℂ) := by
  rw [psiError, principal_psiSum_eq]
  simp [principalIndicator]

/-- The complex norm of the principal error is the real absolute Chebyshev error. -/
theorem norm_principal_psiError_eq (x : ℝ) :
    ‖psiError (1 : DirichletCharacter ℂ 1) x‖ = |Chebyshev.psi x - x| := by
  rw [principal_psiError_eq, Complex.norm_real, Real.norm_eq_abs]

/--
The raw principal-character endpoint supplies the literal Chebyshev square-root
envelope by the proved finite identification. No new normalization axiom is
needed and the constants are unchanged.
-/
theorem principalSquareRootBound_of_rawCharacterEstimate
    (hRaw : RawCharacterEstimate (1 : DirichletCharacter ℂ 1)) :
    PrincipalSquareRootBound := by
  rcases hRaw with ⟨L, C, hL, hC, hbound⟩
  refine ⟨L, C, hL, hC, ?_⟩
  intro x hx
  have hxbound := hbound x hx
  simpa only [norm_principal_psiError_eq] using hxbound

/-- Direct handoff from the existing raw AHVR endpoint to the denominator bridge. -/
theorem eventually_psi_le_linear_of_rawCharacterEstimate
    (hRaw : RawCharacterEstimate (1 : DirichletCharacter ℂ 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1 + ε) * x :=
  eventually_psi_le_linear_of_principalSquareRootBound
    (principalSquareRootBound_of_rawCharacterEstimate hRaw) ε hε

end Zeta3Native
