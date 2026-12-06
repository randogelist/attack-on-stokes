import PrimeNumberTheoremAnd.StrongPNT
import OddZetaConditional.Zeta3Native.BeukersReplay
import OddZetaConditional.Zeta3Native.Spine

/-!
# Closed A-Tier zeta-three theorem

This module closes the native Beukers receiver with the actual proved
`StrongPNT` theorem.  It introduces no project axiom and has no provider
argument.  The external theorem source is the exact public StrongPNT package
ported without Lean theorem-source changes to the project's Lean 4.33.0 and
Mathlib foundation.
-/

set_option autoImplicit false
noncomputable section

open Filter Function Real Asymptotics

namespace Zeta3Native.ATierClosed

/-- The proved StrongPNT theorem inhabits the exact arithmetic interface already
consumed by the native zeta-three receiver. -/
theorem strongPNTInput : Zeta3Native.StrongPNTInput := by
  rcases StrongPNT with ⟨c, hc, hBigO⟩
  refine ⟨c, hc, ?_⟩
  change Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => Chebyshev.psi x - x)
      (fun x : ℝ =>
        x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) at hBigO
  exact hBigO

/-- Closed, no-argument irrationality theorem for the actual real value of
zeta at three. -/
theorem ZETA3_A_TIER : Irrational Zeta3Native.zetaThree :=
  Zeta3Native.irrational_of_beukers_and_strongPNT
    Zeta3Native.beukersEndpoints strongPNTInput

/-- Closed theorem for the real part of Mathlib's actual Riemann-zeta value. -/
theorem ZETA3_RIEMANN_REALPART_A_TIER :
    Irrational (riemannZeta (3 : ℂ)).re := by
  rw [Zeta3Native.riemannZeta_three_re_eq]
  exact ZETA3_A_TIER

/-- The actual complex Riemann-zeta value at three is not a rational embedding. -/
theorem ZETA3_RIEMANN_NO_RATIONAL_A_TIER :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) := by
  rintro ⟨q, hq⟩
  apply ZETA3_A_TIER
  refine ⟨q, ?_⟩
  have hreal := congrArg Complex.re hq
  simpa [Zeta3Native.riemannZeta_three_eq] using hreal

end Zeta3Native.ATierClosed
