import KTheta6N.Spine.KThetaNormalizerIntegral

/-!
# Exact integer exponents for the compact normalizer

Definitions only. These declarations do not assert the local valuation
bounds, their prime-sum asymptotics, or normalized coefficient integrality.
Those are separate proof obligations.

Traceability: KTHETA_FROZEN_FIVE_RATES_B_TIER.txt, lines 342–366 (small),
245–313 (middle slots and the fixed level), and 409–439 (high).
The formulas are also expanded in /tmp/kt_norm_math.txt.

All charges and all possibly negative differences are in Int. Natural
subtraction occurs only in `6*n-1`, the nonnegative exponent appearing in
the existing definition Family.scale. The schedule is identically zero
for n<466561. Primality is filtered by the normalizer; local mathematical
interpretations of the profile concern prime p only.
-/

namespace KTheta.Normalization.Profile

open scoped BigOperators

noncomputable section

/-- Sufficient for p>n/108 to imply p>=5 and p^2>40*n+10. -/
def localThreshold : ℕ := 466561

/-- Exact factorial valuation, explicitly cast before any subtraction. -/
def factorialValuation (p m : ℕ) : ℤ :=
  Int.ofNat (padicValNat p (Nat.factorial m))

/-- Exact valuation of the scalar Family.scale n. This is a definition of
the integer formula, not yet a theorem identifying it with that valuation. -/
def sigma (n p : ℕ) : ℤ :=
  12 * Int.ofNat n * factorialValuation p (8*n)
    - 60 * Int.ofNat n * factorialValuation p n
    + Int.ofNat (6*n-1) * Int.ofNat (padicValNat p 4)
    - 2 * ∑ j ∈ Finset.Ico 1 (6*n), factorialValuation p (2*j)

/-- Universal crude coefficient exponent, used in the small band. -/
def Lsmall (n p : ℕ) : ℤ :=
  -(36 * Int.ofNat n * Int.ofNat (Nat.log p (34*n+2)))
    - 6 * Int.ofNat n * Int.ofNat (padicValNat p 24)

/-- Count indices a congruent to either c or -c modulo p. The disjunction
in one filter counts each a only once, including the zero class. -/
def classCount (m p c : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun (a : ℕ) =>
    a % p = c % p ∨ (a+c) % p = 0)).card

/-- Square-disk scale: two at zero, one at an ordinary class. -/
def classScale (c : ℕ) : ℤ := if c = 0 then 2 else 1

/-- Numerator exponent five minus the full denominator occupancy. -/
def alpha (n p c : ℕ) : ℤ :=
  5 * Int.ofNat (classCount n p c) - Int.ofNat (classCount (8*n) p c)

/-- Frozen shift-one level. Nat division is floor division here. -/
def middleLevel (n p : ℕ) : ℤ := Int.ofNat ((18*n)/p) - 1

/-- Difference from the first slot of one square class. -/
def middleOffset (n p c : ℕ) : ℤ :=
  middleLevel n p - classScale c * alpha n p c

/-- Number of strictly positive deficits in a progression of spacing 2e.
Since 2e is positive (2 or 4), signed Euclidean division implements
ceil(A/(2e)) as (A+2e-1)/(2e), including when A is negative. -/
def middleSlotCount (n p c : ℕ) : ℤ :=
  max 0 ((middleOffset n p c + 2*classScale c - 1) / (2*classScale c))

/-- Closed finite sum of positive deficits:
q*A-e*q*(q-1), with q=max(0,ceil(A/(2e))). In particular the zero class
has spacing four; it does not use the ordinary spacing-two expression. -/
def middleDeficit (n p c : ℕ) : ℤ :=
  let q : ℤ := middleSlotCount n p c
  q * middleOffset n p c - classScale c * q * (q-1)

/-- Exact dual-cutoff middle exponent. For odd p, range(p/2+1) is precisely
c=0,...,(p-1)/2. The mathematical middle regime has p>=5. -/
def Lmiddle (n p : ℕ) : ℤ :=
  sigma n p + Int.ofNat (6*n) * middleLevel n p
    - (∑ c ∈ Finset.range (p/2+1), middleDeficit n p c)
    - 4 * Int.ofNat (6*n)

/-- Exact size allowance for the possibly nonintegral polynomial corner. -/
def highCorner (n p : ℕ) : ℤ :=
  max 0 (9 * Int.ofNat n - 2 * Int.ofNat p + 2)

/-- Number of nonzero-class high poles in the first high strip. -/
def highPoleCount (n p : ℕ) : ℤ :=
  8 * Int.ofNat n - Int.ofNat p - 1

/-- Protected high poles in the first high strip. -/
def protectedHighPoleCount (n p : ℕ) : ℤ :=
  2 * Int.ofNat n +
    min (Int.ofNat n) (8 * Int.ofNat n - 2 * Int.ofNat p)

/-- Exact raw determinant lower exponent b_p. This total definition is
intended for p>3*n; each integer constant and the +2 in highCorner matter. -/
def highRaw (n p : ℕ) : ℤ :=
  if p ≤ 4*n then
    -7 * highPoleCount n p + 5 * protectedHighPoleCount n p
      - 6 - highCorner n p
  else if 3*p ≤ 16*n then
    if 2*p ≤ 9*n then
      4 - 3 * Int.ofNat p - 6 * Int.ofNat n - highCorner n p
    else
      7 * Int.ofNat p - 51 * Int.ofNat n - 1 - highCorner n p
  else if p ≤ 8*n then
    let d : ℤ := 8 * Int.ofNat n - Int.ofNat p;
    -1 - 7*d + 5 * min (Int.ofNat n) d
  else
    0

/-- Exact high exponent including the factorial scale. -/
def Lhigh (n p : ℕ) : ℤ := sigma n p + highRaw n p

/-- Total finite-support schedule. Bounds are only required eventually;
setting every early exponent to zero gives the multiplier one there. -/
def L (n p : ℕ) : ℤ :=
  if n < localThreshold then 0
  else if 108*p ≤ n then Lsmall n p
  else if p ≤ 3*n then Lmiddle n p
  else if p ≤ 12*n then Lhigh n p
  else 0

/-- The explicit positive rational product; its exponents may have either
sign. Positivity is already supplied by compactNormalizer_pos. -/
def multiplier (n : ℕ) : ℚ :=
  KTheta.Normalization.compactNormalizer L n

end
end KTheta.Normalization.Profile
