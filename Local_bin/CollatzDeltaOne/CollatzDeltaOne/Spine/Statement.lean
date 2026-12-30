import Mathlib
import CollatzDensity

/-! The success set uses the project's ordinary map. The list count excludes its
upper endpoint, so X+1 is intentional. All powers below are symbolic. -/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace CollatzDeltaOne

def hit (n : ℕ) : Prop := CollatzDensity.Predecessor 1 n

def share (X : ℕ) : ℝ :=
  (DensityCounts.count hit (X + 1) : ℝ) / (X : ℝ)

def Q : ℕ := 2 ^ 40
def L : ℕ := 3 ^ (2 ^ 34 : ℕ)

def weight : ℝ := ((2 * (L : ℝ)) ^ Q) / ((4 : ℝ) ^ (Q * L))
def kappa : ℝ := 99 / 1000 * weight
def drift : ℝ := Real.log (4 / 3) / 2
def lower : ℝ := kappa / (4 * drift)

end CollatzDeltaOne

namespace CollatzDensity

def COLLATZ_POSITIVE_NATURAL_DENSITY : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Tendsto (fun X : ℕ =>
      (DensityCounts.count (Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
      atTop (𝓝 δ)

def COLLATZ_EXPLICIT_NATURAL_DENSITY : Prop :=
  0 < CollatzDeltaOne.lower ∧
    ∃ δ : ℝ, CollatzDeltaOne.lower ≤ δ ∧ δ ≤ 1 ∧
      Tendsto CollatzDeltaOne.share atTop (𝓝 δ)

end CollatzDensity
end
