import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi

/-! Finite periodic lattice modes and their Stokes eigenvalue. -/

set_option autoImplicit false
open scoped BigOperators

noncomputable section
namespace ModifiedNSE

abbrev Mode (d : ℕ) := Fin d → ℤ

def latticeSq {d : ℕ} (k : Mode d) : ℤ :=
  ∑ i : Fin d, (k i) ^ 2

/-- Nonzero lattice modes in the Euclidean ball of radius N. -/
def unitModes (d N : ℕ) : Finset (Mode d) := by
  classical
  let indices : Finset (Fin d → Fin (2 * N + 1)) := Finset.univ
  let cube : Finset (Mode d) :=
    indices.image (fun q i => ((q i).val : ℤ) - (N : ℤ))
  exact cube.filter (fun k => k ≠ 0 ∧ latticeSq k ≤ (N : ℤ) ^ 2)

namespace Wiener

def eigenvalue {d : ℕ} (k : Mode d) : ℝ := (2 * Real.pi) ^ 2 * (latticeSq k : ℝ)

end Wiener
end ModifiedNSE
end
