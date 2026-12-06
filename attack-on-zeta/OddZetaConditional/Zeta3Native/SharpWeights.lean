import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Literal finite weights shared by the sharp-input cofinal bridge. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Zeta3Native.SharpWeights

def movingExponent (X : ℕ) : ℝ :=
  1 / 2 + LanglandsAssembly.AHVRPNTSharpCutoff.width X

def weight (σ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-σ)

def weightMass (σ : ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, weight σ n

def primeWeightSum (σ : ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * weight σ n

end Zeta3Native.SharpWeights
