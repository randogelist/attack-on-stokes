import KTheta6N.Spine.P3MidRate

/-!
Candidate uniform bounds for the integer progression deficits used in the
middle-prime comparison. These are generic arithmetic estimates only: the
link to the actual frozen class counts, weighted prime limit and middle-rate
endpoint is still open. This file has not been run through Lean.
-/

namespace KTheta.Phase5.Rates

/-- An ordinary square-class progression of initial deficit at most 3671 has
total deficit at most four million. -/
theorem ordinary_deficit_uniform (d : ℤ) (hd : d ≤ 3671) :
    let q : ℤ := max 0 ((d+1)/2)
    q*d - q*(q-1) ≤ 4000000 := by
  dsimp only
  let q : ℤ := max 0 ((d+1)/2)
  change q*d - q*(q-1) ≤ 4000000
  have hq : 0 ≤ q := le_max_left _ _
  have hqhi : q ≤ 1836 := by
    dsimp only [q]
    apply max_le
    · norm_num
    · omega
  have hprod : 0 ≤ q * (3671-d) := mul_nonneg hq (by omega)
  nlinarith [sq_nonneg (q-1836)]

/-- The zero-class progression has spacing four and the same uniform cap. -/
theorem zero_deficit_uniform (d : ℤ) (hd : d ≤ 3671) :
    let q : ℤ := max 0 ((d+3)/4)
    q*d - 2*q*(q-1) ≤ 4000000 := by
  dsimp only
  let q : ℤ := max 0 ((d+3)/4)
  change q*d - 2*q*(q-1) ≤ 4000000
  have hq : 0 ≤ q := le_max_left _ _
  have hqhi : q ≤ 919 := by
    dsimp only [q]
    apply max_le
    · norm_num
    · omega
  have hprod : 0 ≤ q * (3671-d) := mul_nonneg hq (by omega)
  nlinarith [sq_nonneg (q-1)]

end KTheta.Phase5.Rates
