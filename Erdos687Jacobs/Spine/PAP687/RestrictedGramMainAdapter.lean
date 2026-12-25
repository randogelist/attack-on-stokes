import Spine.PAP687.FullCRTMainGram
import Spine.PAP687.RestrictedRamanujanGram
import Spine.PAP687.RestrictedGramQuadratic

/-!
PAP-687 prelean: attach the explicit D184 full-CRT tensor Gram
to the restricted rough-set Gram decomposition.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (primeModulus : P → ℕ)
variable (hprime : ∀ p, Nat.Prime (primeModulus p))

/-- D184 main term, scaled by the actual rough population size. -/
def papFullBoxMain
    (S : Finset ℤ)
    (x y : FullCRTBox primeModulus) : ℝ :=
  (S.card : ℝ) * fullCRTMainGram primeModulus x y

/-- The PAP discrepancy is now relative to the explicit D184
kernel, not an arbitrary supplied matrix. -/
def papRoughGramDiscrepancy
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) : ℝ :=
  restrictedRamanujanGram packet S x y -
    papFullBoxMain primeModulus S x y

/-- Exact full-box plus discrepancy decomposition with D184
normalization fixed. -/
theorem papRestrictedGram_eq_main_add_error
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) :
    restrictedRamanujanGram packet S x y =
      papFullBoxMain primeModulus S x y +
        papRoughGramDiscrepancy primeModulus packet S x y := by
  simp [papRoughGramDiscrepancy]

end Erdos687Jacobs.Spine.PAP687
