import Spine.PAP687.CRTGram
import Mathlib.NumberTheory.Primorial

/-!
PAP-687 prelean: concrete residue-hit relation on a finite
population, indexed by a finite set of prime moduli.

The density is supplied separately because the exact finite
population need not have uniform residue distribution.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (modulus : P → ℕ)
variable (population : Finset ℤ)

/-- Residue classes are dependent on the prime modulus. -/
abbrev ResidueFamily := ∀ p : P, ZMod (modulus p)

/-- The exact hit relation for an integer in the population. -/
def residueHit (b : ResidueFamily modulus) (p : P) (n : ℤ) : Prop :=
  (n : ZMod (modulus p)) = b p

/-- Finite occupancy count for a selected residue. -/
def residueOccupancy (b : ResidueFamily modulus) (p : P) : ℕ :=
  (population.filter fun n => residueHit modulus b p n).card

/-- Centered occupancy discrepancy with an explicitly supplied
real density for each modulus. -/
def residueDiscrepancy
    (b : ResidueFamily modulus) (density : P → ℝ) (p : P) : ℝ :=
  (residueOccupancy modulus population b p : ℝ) -
    density p * (population.card : ℝ)

end Erdos687Jacobs.Spine.PAP687
