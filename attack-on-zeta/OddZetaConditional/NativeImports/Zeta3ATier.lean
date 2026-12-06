import OddZetaConditional.NativeImports.Zeta3
import OddZetaConditional.Zeta3Native.ATierClosed

/-!
# Stable closed A-Tier import for zeta three

Unlike the parameterized `ZETA3` interface, the declarations in this module
have no provider argument.  They delegate to the theorem-backed StrongPNT
closure and are intended to be supplied only together with the exact compiled
StrongPNT import closure.
-/

set_option autoImplicit false
noncomputable section

namespace NumberTheory.NativeImports

/-- Closed strict-A-Tier candidate for the actual real value of zeta at three. -/
theorem ZETA3_A_TIER : Irrational Zeta3Value :=
  Zeta3Native.ATierClosed.ZETA3_A_TIER

/-- Closed strict-A-Tier candidate for the real part of `riemannZeta 3`. -/
theorem ZETA3_RIEMANN_REALPART_A_TIER :
    Irrational (riemannZeta (3 : ℂ)).re :=
  Zeta3Native.ATierClosed.ZETA3_RIEMANN_REALPART_A_TIER

/-- Closed strict-A-Tier candidate excluding rational complex embeddings. -/
theorem ZETA3_RIEMANN_NO_RATIONAL_A_TIER :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) :=
  Zeta3Native.ATierClosed.ZETA3_RIEMANN_NO_RATIONAL_A_TIER

end NumberTheory.NativeImports
