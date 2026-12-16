import BKQRH_OZDI.Spine.Reverse
namespace BKQRH_OZDI
open BKQ BKQ.RHRamanujan
theorem equivalence (D : CanonicalBKQROddData)
    (cx : CX_ARITHMETIC_TRANSPORT)
    (real_axis : ∀ k : ℕ, 1 ≤ k →
      (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).im = 0) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  ⟨forward D cx, reverse_of_readout D (fun h => reverse_of_real_axis h real_axis)⟩
end BKQRH_OZDI
#print axioms BKQRH_OZDI.rational_coordinate_impossible
#print axioms BKQRH_OZDI.reverse_of_real_axis
#print axioms BKQRH_OZDI.equivalence
