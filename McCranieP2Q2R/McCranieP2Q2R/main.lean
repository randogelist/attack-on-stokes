import McCranieP2Q2R.Spine.BX30Corollaries
import McCranieP2Q2R.Spine.BX31

/-! Public statements for the exponent pattern (2, 2, 1). -/

set_option autoImplicit false

namespace McCranieP2Q2R

theorem main (cx : CX_P2Q2R_DIVISOR_COMPOSITE) : P2Q2R_EXCLUSION :=
  BX31_forward cx

theorem exclusion_iff_divisor_composite :
    P2Q2R_EXCLUSION ↔ CX_P2Q2R_DIVISOR_COMPOSITE :=
  BX31

/-- Expanded statement with the proper-divisor predicate visible. -/
theorem exclude_p2q2r (cx : CX_P2Q2R_DIVISOR_COMPOSITE)
    (k p q r : ℕ) (ho : Odd k) (hk : 1 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let n := p ^ 2 * q ^ 2 * r
    ¬ (0 < k ∧ 1 < n ∧ n = 1 + k * ((∑ i ∈ n.properDivisors, i) - 1)) :=
  main cx k p q r ho hk hp hq hr hpq hpr hqr

end McCranieP2Q2R
