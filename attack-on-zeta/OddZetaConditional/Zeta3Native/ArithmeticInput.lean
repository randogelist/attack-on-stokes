import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Literal arithmetic definitions used by the native zeta-three proof

These definitions are extracted without changing their global names or bodies.
The historical source is AHVRPNT@03d04eadf1a3f54943ee2020a54492f552deaab7:
AHVRPrimeArithmetic, AHVRPrimeMellin, and AHVRPrimeBoundary.

This module supplies only the literal finite arithmetic objects and the raw
estimate proposition. It declares no axiom, imports no sharp-reconstruction
provider, and does not discharge the historical full-AHVR hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace LanglandsAssembly.AHVRPNTSharpCutoff

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

end LanglandsAssembly.AHVRPNTSharpCutoff

namespace AttackOnZeta.Zeta3Framework.NativeArithmetic

def principalIndicator (q : ℕ) : ℂ := if q = 1 then 1 else 0

def psiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊,
    LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff χ n

def psiError {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  psiSum χ t - principalIndicator q * (t : ℂ)

def RawCharacterEstimate {q : ℕ}
    (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
    ∀ t ∈ Set.Ioi (1 : ℝ),
      ‖psiError χ t‖ ≤
        C * (L + Real.log t)^2 * t^(1 / 2 : ℝ)

end AttackOnZeta.Zeta3Framework.NativeArithmetic

