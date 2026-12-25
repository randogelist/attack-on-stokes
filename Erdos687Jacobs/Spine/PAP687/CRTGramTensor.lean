import Spine.PAP687.TensorGram
import Spine.PAP687.RamanujanLocalGram

/-!
PAP-687 prelean: CRT tensorization certificate for local Gram
factors. The global kernel factorization is explicit data.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (B : P → Type*) [∀ p, Fintype (B p)]

/-- Product of local residue-coordinate spaces. -/
abbrev CRTIndex := ∀ p : P, B p

/-- Product kernel obtained from local kernels. -/
def crtProductKernel
    (K : ∀ p, B p → B p → ℂ)
    (x y : CRTIndex B) : ℂ :=
  ∏ p : P, K p (x p) (y p)

/-- A global kernel is certified to be the CRT product of its
local Ramanujan factors. -/
structure CRTGramTensorCertificate
    (W : CRTIndex B → CRTIndex B → ℂ)
    (K : ∀ p, B p → B p → ℂ) where
  factorization : ∀ x y, W x y = crtProductKernel B K x y

/-- The certified CRT product identity can be used pointwise. -/
theorem crtGramTensor_apply
    (W : CRTIndex B → CRTIndex B → ℂ)
    (K : ∀ p, B p → B p → ℂ)
    (C : CRTGramTensorCertificate B W K)
    (x y : CRTIndex B) :
    W x y = crtProductKernel B K x y :=
  C.factorization x y

end Erdos687Jacobs.Spine.PAP687
