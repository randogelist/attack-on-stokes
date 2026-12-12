import KTheta6N.Spine.P7Profile

/-!
Candidate integer-only arithmetic for the seven high-prime strips. This
does not establish the quotient cases, the floor-window membership, or the
real-valued profile comparison. It has not been compiled or audited.
-/

namespace KTheta.Phase8.HighCore

def raw (n p : ℤ) : ℤ :=
  if p ≤ 4*n then
    -7*(8*n-p) + 5*(2*n+min n (8*n-2*p)) - max 0 (9*n-2*p)
  else if 3*p ≤ 16*n then
    if 2*p ≤ 9*n then -3*p-6*n-max 0 (9*n-2*p)
    else 7*p-51*n-max 0 (9*n-2*p)
  else if p ≤ 8*n then -7*(8*n-p)+5*min n (8*n-p)
  else 0

def affine (n p : ℤ) : ℤ :=
  if 2*p ≤ 7*n then 15*p-62*n
  else if p ≤ 4*n then 5*p-27*n
  else if 2*p ≤ 9*n then 2*p-27*n
  else if p ≤ 6*n then 10*p-63*n
  else if p ≤ 7*n then 8*p-51*n
  else if p ≤ 8*n then 3*p-16*n
  else p-12*n

/-- The algebraic strip calculation, assuming the three quotient cases.
The separate bridge to `integerScaffold` and `profileWeight` is required. -/
theorem affine_identity (n p q : ℤ) (hn : 0 ≤ n)
    (hp : 3*n < p) (hp12 : p ≤ 12*n)
    (hq2 : p ≤ 4*n → q = 2)
    (hq1 : 4*n < p → p ≤ 8*n → q = 1)
    (hq0 : 8*n < p → q = 0) :
    12*n*q - (max 0 (12*n-p) + max 0 (12*n-2*p) +
      max 0 (12*n-3*p)) + raw n p = affine n p := by
  by_cases h4 : p ≤ 4*n
  · have hq := hq2 h4
    subst q
    simp only [raw, affine, h4, if_true, max_def, min_def]
    split_ifs <;> omega
  · by_cases h8 : p ≤ 8*n
    · have hq := hq1 (by omega) h8
      subst q
      simp only [raw, affine, h4, h8, if_true, if_false, max_def, min_def]
      split_ifs <;> omega
    · have hq := hq0 (by omega)
      subst q
      simp only [raw, affine, h4, h8, if_false, max_def, min_def]
      split_ifs <;> omega

end KTheta.Phase8.HighCore
