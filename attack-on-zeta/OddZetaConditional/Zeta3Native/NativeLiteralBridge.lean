import OddZetaConditional.Zeta3Native.ArithmeticInput
import OddZetaConditional.Zeta3Native.FiniteArithmetic
import OddZetaConditional.Zeta3Native.ExplicitEnvelope
import Lean.Elab.Tactic.NormCast

/-!
# Literal principal AHVR arithmetic and the native finite sum

The historical raw predicate keeps its exact existing definitions. At modulus
one, its complex prime-power sum is the real finite Mangoldt sum used by the
native denominator proof. This identification is finite and exact.
-/

set_option autoImplicit false
noncomputable section

open AttackOnZeta.Zeta3Framework.NativeArithmetic

namespace Zeta3Native.NativeAHVR

theorem principal_twistCoeff_eq_vonMangoldt (n : ℕ) :
    LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff
        (1 : DirichletCharacter ℂ 1) n =
      (ArithmeticFunction.vonMangoldt n : ℂ) := by
  unfold LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff
  rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul]

theorem principal_psiSum_eq (x : ℝ) :
    psiSum (1 : DirichletCharacter ℂ 1) x = (FiniteArithmetic.psi x : ℂ) := by
  unfold psiSum FiniteArithmetic.psi
  simp only [principal_twistCoeff_eq_vonMangoldt]
  norm_cast

theorem principal_psiError_eq (x : ℝ) :
    psiError (1 : DirichletCharacter ℂ 1) x =
      ((FiniteArithmetic.psi x - x : ℝ) : ℂ) := by
  rw [psiError, principal_psiSum_eq]
  simp [principalIndicator]

theorem norm_principal_psiError_eq (x : ℝ) :
    ‖psiError (1 : DirichletCharacter ℂ 1) x‖ = |FiniteArithmetic.psi x - x| := by
  rw [principal_psiError_eq, Complex.norm_real, Real.norm_eq_abs]

/-- Exact constants and literal finite arithmetic, with no normalization axiom. -/
theorem squareRootErrorBound_of_rawCharacterEstimate
    (hRaw : RawCharacterEstimate (1 : DirichletCharacter ℂ 1)) :
    ExplicitEnvelope.SquareRootErrorBound FiniteArithmetic.psi := by
  rcases hRaw with ⟨L, C, hL, hC, hbound⟩
  refine ⟨L, C, hL, hC, ?_⟩
  intro x hx
  have hxbound := hbound x hx
  simpa only [norm_principal_psiError_eq] using hxbound

end Zeta3Native.NativeAHVR
