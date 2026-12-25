import Spine.PAP687.FullCRTMainGram
import Spine.PAP687.RestrictedRamanujanGram
import Spine.PAP687.RestrictedGramQuadratic

/-!
PAP-687 prelean: attach the explicit D184 full-CRT tensor Gram
to the restricted rough-set Gram decomposition.

Normalization follows D185: the full-box average is N/d times
the unnormalized complete-residue Gram K_d, where d is the
product of the local prime moduli.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (primeModulus : P → ℕ)
variable (hprime : ∀ p, Nat.Prime (primeModulus p))

/-- Product modulus d for the finite CRT coordinate family. -/
def papCRTModulus : ℕ :=
  ∏ p : P, primeModulus p

/-- D184 full-box main term with the D185 average normalization N/d. -/
def papFullBoxMain
    (S : Finset ℤ)
    (x y : FullCRTBox primeModulus) : ℝ :=
  ((S.card : ℝ) / (papCRTModulus primeModulus : ℝ)) *
    fullCRTMainGram primeModulus x y

/-- Normalized prime-pair columns contribute an additional 1/d
factor to the raw Ramanujan Gram. -/
def papNormalizedFullBoxMain
    (S : Finset ℤ)
    (x y : FullCRTBox primeModulus) : ℝ :=
  ((S.card : ℝ) / (papCRTModulus primeModulus : ℝ) ^ 2) *
    fullCRTMainGram primeModulus x y

/-- Raw Ramanujan Gram discrepancy, normalized as in D185. -/
def papRoughGramDiscrepancy
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) : ℝ :=
  restrictedRamanujanGram packet S x y -
    papFullBoxMain primeModulus S x y

/-- Exact full-box plus discrepancy decomposition with D184
kernel and D185 N/d normalization fixed. -/
theorem papRestrictedGram_eq_main_add_error
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) :
    restrictedRamanujanGram packet S x y =
      papFullBoxMain primeModulus S x y +
        papRoughGramDiscrepancy primeModulus packet S x y := by
  simp [papRoughGramDiscrepancy]

/-- The CRT modulus is positive because every local modulus is prime. -/
theorem papCRTModulus_pos :
    0 < papCRTModulus primeModulus := by
  unfold papCRTModulus
  exact Finset.prod_pos fun p hp => (hprime p).pos

end Erdos687Jacobs.Spine.PAP687
