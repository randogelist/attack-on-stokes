import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Shared literal AHVR arithmetic coefficient

This definition is shared by the sharp-reconstruction and raw-estimate
consumers. Its global name and body are unchanged from both original sources.
This module imports no reconstruction provider and declares no axiom.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.AHVRPNTSharpCutoff

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

end LanglandsAssembly.AHVRPNTSharpCutoff
