import Mathlib
import Spine.PAP687.RamanujanLocalGram

/-!
PAP-687 prelean: explicit D184 full-residue CRT tensor Gram.

For each prime coordinate p, the local factor is pI-J on
ZMod p. The global full-box kernel is the product of these
local factors. This fixes the normalization that was left
abstract in D271.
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

/-- If two CRT vectors differ at one local coordinate, the
full-box tensor Gram entry vanishes. -/
theorem fullCRTMainGram_offdiag
    (x y : FullCRTBox primeModulus)
    (p₀ : P) (hxy : x p₀ ≠ y p₀) :
    fullCRTMainGram primeModulus x y = 0 := by
  unfold fullCRTMainGram
  apply Finset.prod_eq_zero (Finset.mem_univ p₀)
  simp [fullCRTLocalFactor, hxy]

end Erdos687Jacobs.Spine.PAP687
