import OddZetaConditional.Zeta3Native.SharpCofinal

/-!
# Closed sharp soft-A endpoints using the existing project axiom

The explicit implication remains in SharpCofinal. This module specializes
the project's existing standing sharp-reconstruction axiom to the primitive
principal character modulo one, then applies that proved implication.

No axiom is declared here. The selected nonstandard input is exactly
LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta3Native.SharpSoftA

/-- The existing project axiom at the actual primitive principal character.
The primitive-character fact is Mathlib's level-one theorem. -/
theorem principal_sharpReconstruction :
    LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
      (1 : DirichletCharacter ℂ 1) :=
  LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional
    1 (1 : DirichletCharacter ℂ 1)
    (DirichletCharacter.isPrimitive_one_level_one (R := ℂ))

/-- Actual real zeta-three irrationality in the existing sharp soft-A theory. -/
theorem ZETA3_IRRATIONAL : Irrational zetaThree :=
  SharpCofinal.irrational_zetaThree_of_sharpReconstruction
    principal_sharpReconstruction

/-- Irrationality of the real part of Mathlib's actual Riemann-zeta value. -/
theorem ZETA3_RIEMANN_REALPART : Irrational (riemannZeta (3 : ℂ)).re :=
  SharpCofinal.irrational_riemannZeta_three_re_of_sharpReconstruction
    principal_sharpReconstruction

/-- The actual complex Riemann-zeta value is not a rational embedding. -/
theorem ZETA3_RIEMANN_NO_RATIONAL :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) := by
  rintro ⟨q, hq⟩
  apply ZETA3_IRRATIONAL
  refine ⟨q, ?_⟩
  have hreal := congrArg Complex.re hq
  simpa [riemannZeta_three_eq] using hreal

end Zeta3Native.SharpSoftA
