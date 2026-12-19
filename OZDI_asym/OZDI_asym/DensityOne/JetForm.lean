import OZDI_asym.DensityOne.Monomials
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def rate (k : ℕ) : ℝ := 2 * (k : ℝ) + 3

def atom (j : Index) (x : ℝ) : ℝ := x ^ j.2 * Real.exp (-(rate j.1 * x))

def jetForm (S : Finset Index) (a : Index → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ S, a j * atom j x

def stair (S : Finset Index) : Prop :=
  ∀ k m : ℕ, (k, m+1) ∈ S → (k, m) ∈ S

def lowerRow (S : Finset Index) (a : Index → ℝ) (k : ℕ) (j : Index) : ℝ :=
  (rate k - rate j.1) * a j +
    if (j.1, j.2+1) ∈ S then ((j.2 : ℝ)+1) * a (j.1,j.2+1) else 0

def apart (Z : Finset ℝ) (d : ℝ) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, x < y → d ≤ y - x

end Secondgen.Admission.OZDIAsym.DensityOne

end
