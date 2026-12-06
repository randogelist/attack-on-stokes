import OddZetaConditional.Zeta3Native.NativeAHVR
import OddZetaConditional.Zeta3Native.SharpCofinal

/-!
# Strict A-Tier zeta-three provider interface

This module contains no project axiom and imports neither closed soft-A
wrapper. It exposes the two exact proved receiver inputs as explicit provider
proofs and assembles either one into irrationality of the actual zeta value.

The provider argument is deliberately visible. A downstream theorem may supply
it by importing a proved project endpoint; declaring a new axiom of the same
type would remain a soft-A specialization and is not promoted by this module.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta3Native.ATier

/-- Exact raw arithmetic interface consumed by the proved native receiver. -/
abbrev RawProvider : Prop :=
  AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
    (1 : DirichletCharacter ℂ 1)

/-- Exact sharp-reconstruction interface consumed by the proved cofinal route. -/
abbrev SharpProvider : Prop :=
  LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
    (1 : DirichletCharacter ℂ 1)

/-- One exact project provider is sufficient. The alternatives are not combined. -/
inductive Provider : Type where
  | raw (proof : RawProvider)
  | sharp (proof : SharpProvider)

/-- Canonical provider link for a proved raw arithmetic endpoint. -/
def providerOfRaw (proof : RawProvider) : Provider :=
  .raw proof

/-- Canonical provider link for a proved sharp-reconstruction endpoint. -/
def providerOfSharp (proof : SharpProvider) : Provider :=
  .sharp proof

/-- A-Tier raw route: all nonstandard mathematics is an explicit hypothesis. -/
theorem irrational_of_rawProvider (proof : RawProvider) :
    Irrational zetaThree :=
  NativeAHVR.irrational_of_rawCharacterEstimate proof

/-- A-Tier sharp route: all nonstandard mathematics is an explicit hypothesis. -/
theorem irrational_of_sharpProvider (proof : SharpProvider) :
    Irrational zetaThree :=
  SharpCofinal.irrational_zetaThree_of_sharpReconstruction proof

/-- Strict package root from either exact theorem-backed provider. -/
theorem ZETA3_IRRATIONAL (provider : Provider) :
    Irrational zetaThree := by
  cases provider with
  | raw proof => exact irrational_of_rawProvider proof
  | sharp proof => exact irrational_of_sharpProvider proof

/-- The strict root stated for Mathlib's actual Riemann-zeta value. -/
theorem ZETA3_RIEMANN_REALPART (provider : Provider) :
    Irrational (riemannZeta (3 : ℂ)).re := by
  rw [riemannZeta_three_re_eq]
  exact ZETA3_IRRATIONAL provider

/-- The actual complex Riemann-zeta value is not a rational embedding. -/
theorem ZETA3_RIEMANN_NO_RATIONAL (provider : Provider) :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) := by
  rintro ⟨q, hq⟩
  apply ZETA3_IRRATIONAL provider
  refine ⟨q, ?_⟩
  have hreal := congrArg Complex.re hq
  simpa [riemannZeta_three_eq] using hreal

end Zeta3Native.ATier
