import Mathlib
import Spine.PAP687.RamanujanLocalGram

/-!
PAP-687 prelean: explicit D184 full-residue CRT tensor Gram.

For each prime coordinate p, the local factor is pI-J on
ZMod p. The global full-box kernel is the product of these
local factors. Off-diagonal entries are generally nonzero:
each differing coordinate contributes -1.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (primeModulus : P → ℕ)
variable (hprime : ∀ p, Nat.Prime (primeModulus p))

/-- Dependent CRT residue box. -/
abbrev FullCRTBox := ∀ p : P, ZMod (primeModulus p)

/-- Local pI-J factor on the residue ring modulo p. -/
def fullCRTLocalFactor (p : P)
    (x y : ZMod (primeModulus p)) : ℝ :=
  if x = y then (primeModulus p : ℝ) - 1 else -1

/-- D184 full-box Gram: tensor product of local pI-J factors. -/
def fullCRTMainGram
    (x y : FullCRTBox primeModulus) : ℝ :=
  ∏ p : P, fullCRTLocalFactor primeModulus p (x p) (y p)


/-- D184 normalized full-residue average: divide the complete
residue sum by the modulus d. -/
def fullCRTNormalizedGram
    (x y : FullCRTBox primeModulus) : ℝ :=
  (∏ p : P, (primeModulus p : ℝ))⁻¹ *
    fullCRTMainGram primeModulus x y

/-- The normalized D184 kernel is the unnormalized tensor Gram
divided by the product modulus. -/
theorem fullCRTNormalizedGram_eq
    (x y : FullCRTBox primeModulus) :
    fullCRTNormalizedGram primeModulus x y =
      (∏ p : P, (primeModulus p : ℝ))⁻¹ *
        fullCRTMainGram primeModulus x y := rfl

/-- Each local factor is exactly pI-J. -/
theorem fullCRTLocalFactor_eq
    (p : P) (x y : ZMod (primeModulus p)) :
    fullCRTLocalFactor primeModulus p x y =
      (if x = y then (primeModulus p : ℝ) else 0) - 1 := by
  by_cases h : x = y <;> simp [fullCRTLocalFactor, h]

/-- The diagonal full-box entry is the product of p-1 factors. -/
theorem fullCRTMainGram_diag
    (x : FullCRTBox primeModulus) :
    fullCRTMainGram primeModulus x x =
      ∏ p : P, ((primeModulus p : ℝ) - 1) := by
  unfold fullCRTMainGram fullCRTLocalFactor
  simp

/-- The full tensor entry is exactly the product of its local
diagonal/off-diagonal values. -/
theorem fullCRTMainGram_entry
    (x y : FullCRTBox primeModulus) :
    fullCRTMainGram primeModulus x y =
      ∏ p : P,
        (if x p = y p then (primeModulus p : ℝ) - 1 else -1) := by
  rfl

/-- At every differing local coordinate, the corresponding
tensor factor is -1 (the full product need not vanish). -/
theorem fullCRTLocalFactor_offdiag
    (p : P) (x y : ZMod (primeModulus p)) (hxy : x ≠ y) :
    fullCRTLocalFactor primeModulus p x y = -1 := by
  simp [fullCRTLocalFactor, hxy]

end Erdos687Jacobs.Spine.PAP687
