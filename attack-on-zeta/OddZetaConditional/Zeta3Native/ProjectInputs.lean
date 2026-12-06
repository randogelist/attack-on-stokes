import OddZetaConditional.Zeta3Native.Spine
import OddZetaConditional.Zeta3Native.AHVRLiteralBridge

/-!
# Explicit Stage 1 source endpoints for native zeta-three

The two axioms below are deliberately visible source cuts authorized for
project nativisation. They are not new proofs of their provider theorems.
The AHVR route reuses the already registered principal raw estimate; it does
not add a square-root, normalization, LCM, or irrationality axiom.

Original Beukers source:
ahhwuhu/zeta_3_irrational@e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1.
StrongPNT source:
AlexKontorovich/PrimeNumberTheoremAnd@3853b4ba456ebf0d441e46c68df49231b5ec0d8a.
Its exact Lean 4.33 port record is Methlib@7c4da834ee304fc68bd50979e7a980bfc9f25d57,
STRONGPNTINTEGRATION/evidence/run-44975991066.json.

The original unconditional package imports none of this module.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta3Native.ProjectInputs

/-- Retained exact analytic/integrality endpoints, pending native source replay. -/
axiom retainedBeukersSource : RetainedBeukersEndpoints

/-- Exact statement projection of the separately ported unconditional StrongPNT. -/
axiom strongPNTSource : StrongPNTInput

/-- Literal principal arithmetic projection of the existing full-AHVR input. -/
theorem selectedPrincipalAHVR : PrincipalSquareRootBound :=
  principalSquareRootBound_of_rawCharacterEstimate
    AttackOnZeta.Zeta3Framework.NativeArithmetic.principalRawCharacterEstimate

/-- Stage 1 formal closure; its source-cut axioms are checked explicitly. -/
theorem ZETA3_NATIVE_STRONGPNT_FORMAL_CLOSURE : Irrational zetaThree :=
  irrational_of_beukers_and_strongPNT retainedBeukersSource strongPNTSource

/-- The AHVR interchange has the same actual zeta value and retained receiver. -/
theorem ZETA3_NATIVE_AHVR_FORMAL_CLOSURE : Irrational zetaThree :=
  irrational_of_beukers_and_principalAHVR retainedBeukersSource selectedPrincipalAHVR

theorem ZETA3_NATIVE_AHVR_RIEMANN_REALPART :
    Irrational (riemannZeta (3 : ℂ)).re := by
  rw [riemannZeta_three_re_eq]
  exact ZETA3_NATIVE_AHVR_FORMAL_CLOSURE

theorem ZETA3_NATIVE_AHVR_RIEMANN_NO_RATIONAL :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) := by
  rintro ⟨q, hq⟩
  apply ZETA3_NATIVE_AHVR_FORMAL_CLOSURE
  refine ⟨q, ?_⟩
  have hreal := congrArg Complex.re hq
  simpa [riemannZeta_three_eq] using hreal

end Zeta3Native.ProjectInputs
