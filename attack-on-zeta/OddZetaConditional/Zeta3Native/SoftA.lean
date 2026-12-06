import OddZetaConditional.Zeta3Native.BeukersReplay
import OddZetaConditional.Zeta3Native.Spine
import OddZetaConditional.Zeta3Native.AHVRLiteralBridge

/-!
# Soft A-Tier zeta-three irrationality from AHVRPNT alone

`AHVRPNT` is the sole selected project axiom: the precise principal-character
square-root error estimate from the full AHVR arithmetic interface. Its type is
`RawCharacterEstimate 1`, including the existing literal finite prime-power sum.
It does not include Beukers facts or an irrationality assertion.

The weaker sharp critical-line zero-statistic statement is a different endpoint;
this module does not claim that statement supplies the square-root estimate.
The retained Beukers facts below are imported with their proof bodies.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta3Native.SoftA

open AttackOnZeta.Zeta3Framework.NativeArithmetic

/-- The complete implication has only the displayed arithmetic hypothesis. -/
theorem irrational_of_AHVRPNT
    (hAHVRPNT : RawCharacterEstimate (1 : DirichletCharacter ℂ 1)) :
    Irrational zetaThree :=
  irrational_of_beukers_and_principalAHVR beukersEndpoints
    (principalSquareRootBound_of_rawCharacterEstimate hAHVRPNT)

/-- Selected soft A-Tier input: the full principal arithmetic AHVRPNT estimate. -/
axiom AHVRPNT : RawCharacterEstimate (1 : DirichletCharacter ℂ 1)

/-- Actual real zeta-three irrationality, with AHVRPNT as the sole project axiom. -/
theorem ZETA3_IRRATIONAL : Irrational zetaThree :=
  irrational_of_AHVRPNT AHVRPNT

/-- The real part of Mathlib's actual Riemann-zeta value at three is irrational. -/
theorem ZETA3_RIEMANN_REALPART : Irrational (riemannZeta (3 : ℂ)).re := by
  rw [riemannZeta_three_re_eq]
  exact ZETA3_IRRATIONAL

/-- The actual complex Riemann-zeta value at three is not a rational embedding. -/
theorem ZETA3_RIEMANN_NO_RATIONAL :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) := by
  rintro ⟨q, hq⟩
  apply ZETA3_IRRATIONAL
  refine ⟨q, ?_⟩
  have hreal := congrArg Complex.re hq
  simpa [riemannZeta_three_eq] using hreal

end Zeta3Native.SoftA
