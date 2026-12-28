import CanonicalURH.M149Transfer.Spine.Gram

/-! A finite map from the rounded Taylor arrays of BX41 to the block inputs.
Both variables are scaled to [-1,1]. Both arrays include the normalization
in (68). The line orientation is applied here. The cutoff estimate is separate. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer

abbrev Mode (j : ℕ) := Fin (32 * 2^(j+1) + 1)

def gauss (a : ℚ × ℚ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

/-- Integral of the scaled v monomial over one physical cell. -/
def cellMoment (p : ℕ) : ℚ :=
  if Even p then 1 / (4 * ((p : ℚ) + 1)) else 0

/-- Power-to-Legendre recursion from x P_r =
((r+1) P_{r+1} + r P_{r-1}) / (2r+1). The r = 0 incoming
contribution from r-1 is killed by its zero numerator. -/
def legWeight : ℕ → ℕ → ℚ
  | 0, r => if r = 0 then 1 else 0
  | n+1, r =>
    legWeight n (r-1) * (r : ℚ) / (2 * (r : ℚ) - 1) +
    legWeight n (r+1) * ((r : ℚ)+1) / (2 * (r : ℚ) + 3)

structure Rounded (L : ℕ) where
  data : (j : ℕ) → Bool → Fin 112 → Fin 80 → Mode j → Mode j →
    Fin (L+1) → ℚ × ℚ

namespace Rounded
variable {L : ℕ} (T : Rounded L)

/-- true selects the right vertical line and false the reflected line.
Indices p and n denote the scaled v and t powers. -/
def integrated (j : ℕ) (t : Fin 80) (n : Mode j) (i : Fin (L+1)) : ℂ :=
  ∑ v : Fin 112, ∑ p : Mode j, (cellMoment p.val : ℂ) *
    (gauss (T.data j true v t p n i) - gauss (T.data j false v t p n i))

def toBlocks : Blocks L where
  leg j t r i := ∑ n : Mode j,
    (legWeight n.val r.val : ℂ) * T.integrated j t n i

/-- Equality of the two arrays forces exact cancellation before squaring. -/
theorem leg_cancel (j : ℕ)
    (he : T.data j true = T.data j false)
    (t : Fin 80) (r : Mode j) (i : Fin (L+1)) :
    T.toBlocks.leg j t r i = 0 := by
  simp [toBlocks,integrated,he]

theorem slice_cancel (j : ℕ) (he : T.data j true = T.data j false) (q : Coeff L) :
    T.toBlocks.slice j q = 0 := by
  simp [Blocks.slice,T.leg_cancel j he]

end Rounded
end UniversalRHTransfer
end
