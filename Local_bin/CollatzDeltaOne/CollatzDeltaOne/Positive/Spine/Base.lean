import CollatzDeltaOne.Spine.Cut
import CollatzUniformPrefixBound.Spine.Block

noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false

def Legal {t : ℕ} (y : ℕ) (w : Word t) : Prop :=
  2^t * y ≡ offset w [MOD 3^wt w]

def mass {t : ℕ} (S : Finset (Word t)) (y : ℕ) : ℝ :=
  ∑ w ∈ S, if Legal y w then (3:ℝ)^wt w / 2^t else 0

/-- The suffix test leaves three extra powers of three in the offset.
The stopped moment in TowardOne.Median pays for this choice of slack. -/
def Good : {t : ℕ} → Word t → Prop
  | 0, _ => True
  | t+1, w => Good (Fin.tail w) ∧ 5*wt w ≤ 3*(t+1)+15

def good (t : ℕ) : Finset (Word t) := univ.filter Good

end CollatzDeltaOne.Positive
end
