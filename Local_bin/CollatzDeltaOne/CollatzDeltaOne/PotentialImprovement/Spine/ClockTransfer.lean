import CollatzDeltaOne.PotentialImprovement.Spine.FrozenScalar

namespace CollatzDeltaOne.PotentialImprovement

theorem reciprocalMassTransfer (mass delta C L : ℝ)
    (hL : 0 < L)
    (hLower : C ≤ mass)
    (hUpper : mass ≤ delta*L/4) :
    4*C/L ≤ delta := by
  apply (div_le_iff₀ hL).2
  linarith

theorem reciprocalMassTransferRelaxed (mass delta C L q : ℝ)
    (hL : 0 < L) (hq : 0 < q)
    (hLower : C ≤ mass)
    (hUpper : mass ≤ q*delta*L) :
    C/(q*L) ≤ delta := by
  apply (div_le_iff₀ (mul_pos hq hL)).2
  calc
    C ≤ mass := hLower
    _ ≤ q*delta*L := hUpper
    _ = delta*(q*L) := by ring

end CollatzDeltaOne.PotentialImprovement
