# Universal factor-extrema and divisor-duality identity atlas

**Branch:** `main`  
**Classification:** `STATIC_UNIVERSAL_ARITHMETIC_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** prepared Lean source, universal in the integer parameter.
No native work pass, final certification, selected numerical value, or
computational-compression claim is made by this atlas.

Primary sources:

```text
attack-on-primes/FactorExtrema.lean
attack-on-primes/DivisorComplement.lean
attack-on-primes/FactorExtremaMellin.lean
attack-on-primes/FactorExtremaGibbs.lean
attack-on-primes/FactorExtremaPrimeSupport.lean
attack-on-primes/FactorExtremaStructural.lean
```

This package identifies the least prime factor, greatest prime factor, greatest
proper factor, and least prime coatom as the four canonical corners of one
self-dual divisor geometry.

---

## 1. Divisor-complement anti-equivalence

For a positive integer `n`, define the finite divisor type

```lean
Divisor n := {d : Nat // d belongs to n.divisors}.
```

The complement map is

```text
c_n(d) = n/d.
```

It is an exact self-equivalence:

```lean
DivisorComplement.complement : Divisor n ≃ Divisor n.
```

The source proves:

```text
d * c_n(d) = n;
c_n(c_n(d)) = d;
c_n(1) = n;
c_n(n) = 1.
```

Most importantly, it reverses divisibility:

```lean
complement_dvd_iff:
  c_n(e) divides c_n(d)
    <-> d divides e.
```

The bundled theorem is:

```lean
DIVISOR_COMPLEMENT_SELF_DUALITY:
  0 < n -> DivisorSelfDuality n.
```

Thus the positive divisor lattice is canonically self-dual by an
order-reversing involution.

---

## 2. Least atom and greatest coatom

For `n > 1`:

```text
least prime atom        = Nat.minFac n;
greatest proper divisor = maxProperFactor n = n / Nat.minFac n.
```

The exact product identity is:

```lean
minFac_mul_maxProperFactor:
  Nat.minFac n * maxProperFactor n = n.
```

The greatest-proper-divisor characterization is intrinsic:

```lean
MAX_PROPER_FACTOR_CHARACTERIZATION:
  maxProperFactor n belongs to n.properDivisors
  and every proper divisor d satisfies d <= maxProperFactor n.
```

Complementation sends the least atom to the greatest coatom:

```lean
complement_leastAtom.
```

Primality has the exact coatom criterion:

```lean
maxProperFactor_eq_one_iff_prime:
  maxProperFactor n = 1 <-> Nat.Prime n.
```

This distinguishes the greatest proper divisor from the greatest prime factor.
The former is a coatom of the full divisor lattice; the latter is an atom at the
upper end of prime support.

---

## 3. Greatest atom and least prime coatom

Define

```text
maxPrimeFactor n = greatest prime divisor of n;
leastPrimeCoatom n = n / maxPrimeFactor n.
```

For `n > 1`:

```text
maxPrimeFactor n is prime;
maxPrimeFactor n divides n;
every prime divisor q of n satisfies q <= maxPrimeFactor n.
```

Therefore:

```lean
maxPrimeFactor_isGreatestPrimeAtom.
```

Its complement is the least prime coatom:

```lean
maxPrimeFactor_mul_leastPrimeCoatom:
  maxPrimeFactor n * leastPrimeCoatom n = n;

complement_greatestAtom:
  c_n(greatestAtom) = leastCoatom.
```

The two prime atoms are ordered:

```lean
minFac_le_maxPrimeFactor.
```

The corresponding coatoms are oppositely ordered:

```text
leastPrimeCoatom n <= maxProperFactor n.
```

---

## 4. Four-corner factor geometry

The canonical four corners are:

```text
least atom      = minFac n;
greatest atom   = maxPrimeFactor n;
least coatom    = n / maxPrimeFactor n;
greatest coatom = n / minFac n.
```

Their exact identities are assembled in:

```lean
FACTOR_CORNERS_EXPANDED:
  minFac n * maxProperFactor n = n
  and maxPrimeFactor n * leastPrimeCoatom n = n
  and minFac n <= maxPrimeFactor n
  and leastPrimeCoatom n <= maxProperFactor n.
```

This is the arithmetic form of order reversal under divisor complementation.

---

## 5. Exact divisor Mellin reflection

For real `s` and positive divisor `d`, define the Mellin feature

```text
w_s(d) = exp(-s log d) = d^(-s).
```

The full divisor Mellin polynomial is

```text
D_n(s) = sum_{d|n} d^(-s).
```

Divisor complementation gives the exact finite functional equation:

```lean
DIVISOR_MELLIN_REFLECTION:
  D_n(-s) = exp(s log n) D_n(s).
```

After centering at `1/2 log n`, the polynomial is even:

```lean
CENTERED_DIVISOR_MELLIN_EVEN:
  centeredDivisorMellin n (-s)
    = centeredDivisorMellin n s.
```

This is a finite arithmetic reflection identity. It is not a zeta-function
functional equation and requires no analytic continuation.

---

## 6. Proper/nontrivial Mellin duality

Deleting the trivial divisor `1` on the least-factor side corresponds exactly
to deleting the trivial divisor `n` on the reflected greatest-proper side.

Let

```text
D_n^nontriv(s) = D_n(s)-1;
D_n^proper(s)  = D_n(-s)-exp(s log n).
```

Then:

```lean
PROPER_NONTRIVIAL_MELLIN_DUALITY:
  D_n^proper(s)
    = exp(s log n) D_n^nontriv(s).
```

For the two associated kernels:

```text
K_min(s,t) = D_n^nontriv(s+t);
K_max(s,t) = D_n^proper(s+t),
```

one has the separable positive gauge identity:

```lean
MAX_PROPER_MIN_FACTOR_KERNEL_GAUGE:
  K_max(s,t)
    = g_n(s) g_n(t) K_min(s,t),

  g_n(s)=exp(s log n)>0.
```

Thus the minimum-factor and maximum-proper-factor kernels are the same finite
kernel up to a diagonal positive gauge.

The bundled package is:

```lean
MELLIN_EXTREMA_DUALITY.
```

---

## 7. Gibbs reflection under complementation

Normalize the divisor Mellin weights to a probability mass:

```text
p_{n,s}(d)
  = d^(-s) / D_n(s).
```

For every positive `n`, the masses are nonnegative and sum to one:

```lean
gibbsMass_nonneg;
gibbsMass_sum_one.
```

Divisor complementation transports the `s`-law to the `-s`-law exactly:

```lean
GIBBS_MASS_COMPLEMENT:
  p_{n,s}(n/d) = p_{n,-s}(d).
```

Let

```text
E_n(s) = sum_{d|n} p_{n,s}(d) log d.
```

Then the expectation is reflected around `1/2 log n`:

```lean
LOG_DIVISOR_EXPECTATION_REFLECTION:
  E_n(s) + E_n(-s) = log n.
```

At the unbiased point:

```lean
LOG_DIVISOR_EXPECTATION_ZERO:
  E_n(0) = (log n)/2.
```

The bundled universal theorem is:

```lean
GIBBS_COMPLEMENT_DUALITY:
  0 < n -> GibbsComplementDuality n.
```

This is the measure-level form of the divisor Mellin functional equation. It
states exact transport of the normalized law, not merely equality of partition
functions.

---

## 8. Tropical prime-support laws

Prime support converts multiplication into finite-set union. Its least and
greatest endpoints therefore convert multiplication into `min` and `max`.

For `a,b > 1`:

```lean
MINFAC_MUL_EQ_MIN:
  Nat.minFac(a*b) = min (Nat.minFac a) (Nat.minFac b);

MAX_PRIME_FACTOR_MUL_EQ_MAX:
  maxPrimeFactor(a*b)
    = max (maxPrimeFactor a) (maxPrimeFactor b).
```

The bundled universal theorem is:

```lean
TROPICAL_PRIME_SUPPORT_LAWS.
```

These laws concern the two **prime-support endpoints**. The greatest proper
factor is deliberately excluded because it is a complement coatom, not a prime
support endpoint.

---

## 9. Power invariance and prime-power collapse

Positive powers do not change prime support:

```lean
endpoints_pow:
  minFac(n^k)=minFac(n)
  and maxPrimeFactor(n^k)=maxPrimeFactor(n),
```

for `n>1` and `k != 0`.

The two prime endpoints coincide exactly for one-point prime support:

```lean
minFac_eq_maxPrimeFactor_iff_single_support.
```

One-point support is exactly the standard prime-power property, giving:

```lean
MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER:
  minFac n = maxPrimeFactor n
    <-> IsPrimePow n.
```

Define logarithmic prime-support width

```text
W(n)=log(maxPrimeFactor n)-log(minFac n).
```

Then:

```text
W(n) >= 0;
W(n)=0 <-> n is a prime power.
```

The width is an exact structural diagnostic of collapse of prime support.

---

## 10. Universal structural capstone

For every `n > 1`, `STRUCTURAL_FACTOR_EXTREMA` assembles:

```text
divisor-complement self-duality;
least prime atom;
greatest prime atom;
greatest proper divisor;
least and greatest prime coatoms;
Mellin reflection and kernel gauge;
Gibbs complement duality;
prime-power collapse criterion.
```

The global theorem

```lean
UNIVERSAL_STRUCTURAL_FACTOR_THEORY
```

adds the tropical multiplication laws for all nontrivial factors.

This package is universal and example-free. It contains no Mersenne-specific,
record-prime, progression, probabilistic-conjecture, or asymptotic assumption.
The Gibbs object is an exact finite probability law on divisors.

---

## 11. Relation to the analytic `minFac` GP package

The factor-extrema and analytic-GP packages expose complementary structures:

```text
factor-extrema package:
  divisor lattice order reversal;
  atom/coatom geometry;
  Mellin reflection;
  Gibbs reflection;
  tropical multiplication laws;
  prime-power support width;

analytic minFac package:
  divisor-spectrum ground state;
  covariance kernel;
  free energy;
  Gibbs mean;
  logarithmic slope.
```

The factor-extrema Gibbs law ranges over all positive divisors and is reflected
by `s ↦ -s`; the analytic minFac Gibbs law concentrates on nontrivial divisors
as the inverse temperature tends to infinity. The current source packages do
not claim a computational-compression theorem from combining them.

---

## 12. Strength classification

| Identity | Class | Boundary |
|---|---|---|
| divisor complement involution | exact universal theorem | Requires `n>0`. |
| divisibility reversal | exact universal theorem | Finite divisor lattice only. |
| minFac / max-proper duality | exact universal theorem | No factor computation shortcut. |
| greatest-prime / least-coatom duality | exact universal theorem | No selected integer. |
| Mellin reflection | exact finite functional equation | No analytic continuation. |
| kernel gauge | exact positive diagonal equivalence | Does not establish computational equivalence. |
| Gibbs mass complement | exact finite probability transport | No sampling-complexity claim. |
| logarithmic expectation reflection | exact measure identity | No limiting or asymptotic premise. |
| tropical product laws | exact universal theorem | Inputs nontrivial. |
| prime-power endpoint collapse | exact reversible criterion | Structural classification only. |
| structural capstone | exact universal source theorem | Prepared source, not a native pass. |

---

## 13. Evidence boundary

The current branch registers separate Lake libraries for divisor complement,
factor extrema, Mellin, Gibbs, prime support, and the structural capstone.
Registration in the Lake file and inclusion in the source capstone are source
preparation. No assistant-local Lean, Lake, kernel audit, hashing, worker
assignment, status polling, or evidence promotion was performed for this atlas.
