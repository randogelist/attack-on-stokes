import OddZetaConditional.Zeta3Framework.NativeArithmetic
import OddZetaConditional.Zeta3Native.BeukersCompatibility
import OddZetaConditional.Zeta3Native.SoftAWorkCheck

/-!
# Assigned-worker check for the shared arithmetic definitions

The legacy arithmetic entry imports the sharp donor. Importing it together
with the selected soft-A endpoint checks that both entry paths share the
original declaration names after extraction into ArithmeticInput.

The imported SoftAWorkCheck retains the endpoint dependency gate. This
compatibility target deliberately imports legacy providers, so it remains
separate from NativeWorkCheck's import-exclusion check.

Run only on the assigned native E: worker. This is a work check, with final
certification governed separately by the project workflow.
-/

#check LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff
#check AttackOnZeta.Zeta3Framework.NativeArithmetic.principalIndicator
#check AttackOnZeta.Zeta3Framework.NativeArithmetic.psiSum
#check AttackOnZeta.Zeta3Framework.NativeArithmetic.psiError
#check AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
#check LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional
#check AttackOnZeta.Zeta3Framework.NativeArithmetic.principalRawCharacterEstimate
#check Zeta3Native.denominator_eq_mathlib
#check Zeta3Native.FiniteArithmetic.psi_eq_chebyshev
#check Zeta3Beukers.denominator_eq_lcmUpto

example : AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
    (1 : DirichletCharacter ℂ 1) :=
  Zeta3Native.SoftA.AHVRPNT

example
    (h : AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
      (1 : DirichletCharacter ℂ 1)) : Irrational Zeta3Native.zetaThree :=
  Zeta3Native.SoftA.irrational_of_AHVRPNT h

open Lean

run_cmd Elab.Command.liftCoreM do
  logInfo "ZETA3_ARITHMETIC_COMPATIBILITY_CHECK_COMPLETE"
