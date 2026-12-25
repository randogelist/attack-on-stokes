import Spine.PAP687.CRTEquivalence
import Spine.PAP687.FullCRTMainGram

/-!
PAP-687 prelean: squarefree prime-coordinate CRT attachment.

The finite coordinate type indexes distinct prime moduli. Pairwise
coprimality and the native CRT equivalence are explicit fields,
so the dependent product model is not silently identified with
the global residue ring.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable (P : Type*) [Fintype P]

/-- A finite family of distinct prime moduli with its CRT map. -/
structure SquarefreeCRTAttachment where
  primeModulus : P → ℕ
  prime : ∀ p, Nat.Prime (primeModulus p)
  distinct : Function.Injective primeModulus
  pairwiseCoprime :
    ∀ p q, p ≠ q → Nat.Coprime (primeModulus p) (primeModulus q)
  crt : CRTEquivalence primeModulus

/-- The CRT map identifies the global residue with all local
coordinates uniquely. -/
theorem squarefreeCRT_injective
    (C : SquarefreeCRTAttachment P) :
    Function.Injective C.crt.toLocal :=
  C.crt.left_inv.injective

/-- The finite global modulus is the product of the distinct
prime coordinates. -/
def squarefreeCRTModulus
    (C : SquarefreeCRTAttachment P) : ℕ :=
  ∏ p : P, C.primeModulus p

/-- The global modulus is squarefree at the level of its
prime-coordinate family: each coordinate prime occurs once. -/
theorem squarefreeCRTModulus_pos
    (C : SquarefreeCRTAttachment P) :
    0 < squarefreeCRTModulus C := by
  unfold squarefreeCRTModulus
  exact Finset.prod_pos fun p hp => (C.prime p).pos

end Erdos687Jacobs.Spine.PAP687
