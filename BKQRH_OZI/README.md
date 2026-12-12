# BKQRH → OZI

Lean 4.33.0, 12 December 2026.

**Native work check passed through the Type II partition minimum.**
[Leaner-03 finished with exit 0](https://github.com/randogelist/test/actions/runs/48988460633/job/150677353737)
for [the source at 7952ef52](https://github.com/randogelist/attack-on-stokes/tree/7952ef520113a9074dbb6ef47e7a47830b17e1f5/BKQRH_OZI).
The open step is polynomial cancellation over primes. This is a work check only.

## Forward target

The [native entry point](BKQRH_OZI/main.lean) gives these types in namespace BKQ.

```lean
ozi_zeta_enclosures : ZetaEnclosures

bkqrh_implies_ozi_from_prime_weyl :
  PrimePolynomialWeyl → CX_BKQRH → OZI

bkqrh_implies_ozi_from_mangoldt :
  MangoldtPolynomialWeyl → CX_BKQRH → OZI
```

Either cancellation theorem suffices. They are alternative proof inputs.
The [integer enclosure proof](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/DiskBoxCheck.lean)
verifies all 26 comparisons in the Lean kernel. The geometric, Taylor,
Euler–Maclaurin and numerical estimates now supply the disk argument
internally. The earlier, less specialized reductions remain available.

The requested theorem has type `CX_BKQRH → OZI`.
The declaration `BKQRH_IMPLIES_OZI` names the goal. The package contains
no proof yet of this goal with BKQRH as the sole premise.

**CX.** `CX_BKQRH` abbreviates `PrimeBKQRH`. A continuation B must exist
for the ordered prime-pair limits and the prescribed double series in
Re s > 2. B must be analytic off {1,2}. Every zero of B in 0 < Re s < 1
has Re s = 1/2. The [forward argument](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/OZIImplication.lean)
applies this last clause once at the zero in the radius-0.22 disk around
0.67 + 14.15i. There is no separate RH hypothesis on the Riemann zeta
function and no assumption of OZI or odd-zeta irrationality.

**OZI.** The [definition](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/OZICore.lean)
uses the Euler-product phases from OZI_SCB_TRIPLE_EQUIVALENCE, revision 13,
sections 01–02. For positive m and b put

    F_m(p) = ∏_{ℓ ≤ p prime} (1 − ℓ^(−2m−1))⁻¹
    C_m(p) = fractional part of p^m F_m(p)
    U_mb(X) = (1/π(X)) ∑_{p ≤ X prime} exp(2πi b C_m(p)).

OZI says that ∑_{m,b≥1} 2^(−m−b) |U_mb(X)|² tends to zero as X tends
to infinity. Each prime cutoff is inclusive. Internally m and b are
represented by natural indices one smaller. The two sums are nested.

## Forward proof in the draft

1. Evaluate the prime moments by polynomial cancellation and fixed
   progression density. This identifies the continuation in the strip
   with one quarter of the blend of ζ(s) and ζ(s−1).
2. Apéry bounds the blend parameter. The disk argument produces one zero
   and identifies its real part as 1/2 exactly when every odd value is
   irrational. Apply the critical-line clause of BKQRH at that zero.
3. The smooth-number expansion of the finite Euler product gives

       0 ≤ p^m(ζ(2m+1) − F_m(p)) ≤ ∑_{n>p} n^(−m−1) → 0.

   Thus every fixed character has the same limiting prime mean as
   exp(2πi b p^m ζ(2m+1)). The same polynomial cancellation result
   used in step 1 makes this mean zero for every m and b.
4. The squared norms are bounded by one. Dominated convergence with the
   geometric weights gives OZI. Conversely, positivity isolates any
   fixed frequency. A rational row has a denominator frequency with
   model mean one. The converse `all_odd_of_ozi` needs no equidistribution
   hypothesis.

## Arithmetic obligation and checked analytic reductions

| Native input | More explicit sufficient input | Source |
| --- | --- | --- |
| `PrimePolynomialWeyl` | `MangoldtPolynomialWeyl` requires X⁻¹ Σ_{n≤X} Λ(n)e(Q(n)) → 0 for each positive-degree real polynomial Q with irrational leading coefficient. Here e(x) = exp(2πix). | [VonMangoldt.lean](BKQRH_OZI/Spine/VonMangoldt.lean) |
| `ZetaEnclosures` | `EM12Estimate` bounds the Euler–Maclaurin error at cutoff 16. `DiskCoefficientTests` compares two sets of 13 Taylor coefficients of the explicit approximant. | [DiskCertificate.lean](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/DiskCertificate.lean) |

`bkqrh_implies_ozi_from_estimates` accepts those three more explicit
inputs. The prime reduction bounds the normalized error by
(ψ(X)−θ(X) + π(X)log X−θ(X))/X, which tends to zero by the PNT.
This removes the prime powers and the logarithmic weights. Cancellation
of the twisted sum remains to be formalized.

For the analytic reduction, the draft bounds the approximant by 4608 on
the larger disk. The residuals after subtracting the tabulated quartics
are bounded by 10000 on the radius-3/2 circle. Cauchy's estimate makes
their tails from degree 13 at most 10000·6^(−13)·6/5 < 10^(−6) on
the radius-1/4 disk. The first 13 terms cost at most 14·10^(−6).
The remaining Euler–Maclaurin errors cost at most 2·10^(−6) in the
difference. The combined bound lies below 1/50000.

The alternative `bkqrh_implies_ozi_from_samples` uses [26 rounded centers](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/DiskSamples.lean).
Their coordinates are the integer parts rounded down in billionths of
the residual centers from [verify_disk.py](https://github.com/randogelist/BKQRH/blob/8e46a6fa385522cc7021e93bbe1dba593f99be40/verify_disk.py).
The external integer comparison passed for both tables. In units of
10⁻⁹ the largest upper bounds for degrees 0–4 were 376 and 496. In
units of 10⁻⁶ the bounds for degrees 5–12 were 3561 and 6075.
`diskSampleSlack` checks the rational margins in the Lean draft.
The derivative formulas and enclosures are checked to within 10⁻⁶ in Lean. The finite calculation cannot establish the
analytic remainder or the prime limit.

The [integral reduction](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/EMIntegral.lean)
starts from the exact Euler–Maclaurin identity at cutoff 16. Writing
u = x(1−x) on [0,1] gives

    B₁₂(x) = −691/2730 + 5u² + 10u³ + (17/2)u⁴ + 4u⁵ + u⁶.

Since 0 ≤ u ≤ 1/4, [the polynomial bound](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/EMBernoulli.lean)
gives |B₁₂(x)| ≤ 1/3. For Re w ≥ −1 the absolute integral of the
remainder kernel is at most 16⁻¹⁰/30. After division by 12! the resulting
coefficient is 729/1925 of the previous allowance. The theorem
`bkqrh_implies_ozi_from_integral` still takes three explicit inputs,
`MangoldtPolynomialWeyl`, `EM12Identity` and `DiskSampleAccuracy`.

### Removing the integral identity input

The checked reduction `bkqrh_implies_ozi_from_weyl_and_samples`
takes `MangoldtPolynomialWeyl` and `DiskSampleAccuracy` before `CX_BKQRH`.
The [identity proof](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/EMIdentity.lean)
differentiates a primitive on each interval (N, N+1). The endpoint terms
telescope to the cutoff-16 formula on Re w > 1. The integral is analytic on
Re w > −2 by domination of its derivative. At a target with Re w ≤ 1 and
distance at least 12 from 1, the horizontal line through the target misses
the pole, so analytic uniqueness extends the formula to that point.

### Finite numerical target

[DiskFinite.lean](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/DiskFinite.lean)
expands the first 13 Taylor coefficients at each center into finite
expressions. Its endpoint takes `MangoldtPolynomialWeyl` and
`FiniteDiskTests` before `CX_BKQRH`. At each order n, the rising-product
derivatives obey

    D(r+1,n) = (a+r)D(r,n) + n D(r,n−1).

The last term vanishes at n = 0. The reciprocal term contributes
16(−1)^n n!/(a−1)^(n+1). The exponential term at k contributes
(−log k)^n exp(−a log k). Applying the product rule and dividing by n!
leaves just finite arithmetic and evaluations of log and exp.
An independent 55-digit interval computation gave maximum discrepancies
below 1.37·10⁻⁹ and 1.04·10⁻⁹ for the two tables. The required upper bound
is 10⁻⁶. This numerical check does not supply a proof of `FiniteDiskTests`.

### Reduction to rational arithmetic

The reduction `bkqrh_implies_ozi_from_rational_tests` replaces
`FiniteDiskTests` by [AlgebraicDiskTests](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/DiskAlgebraic.lean).
The remaining comparisons are Euclidean norms of pairs of rational numbers
against 1/2000000. Squaring both sides suffices. For each k from 1 to 16,
factor out a power of 2 to put y in [1,2]. The series argument (y−1)/(y+1)
is then at most 1/3. Use 40 terms for the logarithm and 37 terms for the
exponential scaled by 1/64, followed by raising to power 64. Bounding
the derivatives of the bracket by 4 and using 4^n ≤ 11 n! for n ≤ 12
limits the total error per coefficient to 10⁻⁸.

[The independent integer check](scripts/check_disk_rationals.py) uses
complex disks with centers and error radii scaled by 10⁴⁰. All 26
comparisons passed. The two maximum absolute errors were bounded by
1365·10⁻¹² and 1036·10⁻¹². This script uses no transcendental functions.
Its output does not discharge the Lean proof obligation.

### Integer verification

The Lean source encloses each complex number by two signed integer
coordinates and a radius at scale 10⁴⁰. Products pay for rounding of
both coordinates and the radius. The check uses |x|+|y| to bound the
norm of the integer center. The independent script checks this
rounding rule and a tighter integer square-root estimate. For the Lean
representation, it bounds the two rows by 1930·10⁻¹² and 1456·10⁻¹².
The Lean computation uses `decide +kernel` on all 13 paired comparisons.
The [native build](https://github.com/randogelist/test/actions/runs/48986417378/job/150670892232) checked this computation at fe34c299.

### Prime cancellation

[The inverse estimate](BKQRH_OZI/Spine/MangoldtInverse.lean) is a separate
sufficient route. For each degree d > 0 and threshold ε > 0, it asks for
a bound K such that at every sufficiently large X, any degree-d phase
with normalized von Mangoldt sum of modulus at least ε has

    |q·leadingCoeff − round(q·leadingCoeff)| ≤ K/X

for some 1 ≤ q ≤ K. Irrationality excludes the finite list of multiples
once X is large enough. This argument also allows lower coefficients to
vary with X. The inverse estimate itself remains unproved here. It adds
no premise to the original prime or von Mangoldt reductions.

[Vaughan's identity](BKQRH_OZI/Spine/Vaughan.lean) splits the weighted sum
exactly for every pair of cutoffs. [The short block](BKQRH_OZI/Spine/VaughanBounds.lean) has modulus at most
(log 4 + 4)V/X after normalization, uniformly in the phase. This tends
to zero for any sublinear cutoff V, including ⌊X^δ⌋ for δ < 1. The
grouped Type I and Type II terms still require cancellation estimates.
The theorem `bkqrh_implies_ozi_from_vaughan` keeps both estimates explicit
for a common choice of power cutoffs.

The [bilinear expansion](BKQRH_OZI/Spine/VaughanSums.lean) is over positive
pairs m,n with mn ≤ X. Write A = μ restricted to m ≤ U, B = Λ restricted
to n ≤ V and use * for Dirichlet convolution. Each row has the common
factor exp(2πiQ(mn))/X.

| Term | Extra restrictions | Coefficient | Bound in absolute value |
| --- | --- | --- | --- |
| [Type I, first](BKQRH_OZI/Spine/VaughanCoefficients.lean) | m ≤ U | A(m) log n | log n |
| [Type I, subtracted](BKQRH_OZI/Spine/VaughanCoefficients.lean) | m ≤ UV | (A * B)(m) | log m |
| [Type II](BKQRH_OZI/Spine/VaughanTail.lean) | m > U and n > V | (Σ_{d∣m, d>U} μ(d)) Λ(n) | τ(m) log n |

Here τ(m) is the number of positive divisors of m. The Type I estimate
is required for the difference of the first two sums. These coefficient
bounds do not by themselves imply either limit.

The [arithmetic check](scripts/check_vaughan.py) verifies the pointwise
identity and coefficient bounds for 1 ≤ n ≤ 200, 14 choices of U and 12
choices of V. These 33,600 cases include zero cutoffs and cutoffs larger
than every index. Exponentiating converts every logarithmic comparison
into an exact calculation with positive integers.

### Type II by rows

For each m > U with m(V+1) ≤ X, put

    H(m) = ∑_{V<n≤X/m} Λ(n) exp(2πiQ(mn)).

The [Cauchy–Schwarz bound](BKQRH_OZI/Spine/VaughanEnergy.lean) groups
these rows by any natural-valued function of m. For the resulting
partition into sets T it gives

    |Type II| ≤ (1/X) ∑_T √((∑_{m∈T} τ(m)²) (∑_{m∈T} |H(m)|²)).

Grouping m by ⌊log₂ m⌋ keeps the row lengths comparable within a block.
This removes the Möbius factor from the oscillating sums. The smallest
upper bound of this form is exactly Σ_m τ(m)|H(m)|/X. It is attained by
taking every row as its own block.

**Limitation.** The [paper obstruction](Vaughan-obstruction.md) gives one
irrational α and one cutoff sequence for which even that minimum tends
to infinity for every fixed monomial phase αx^d, d ≥ 1, with positive
power exponents γ + δ < 1. Taking absolute values of the combined Type I
rows also fails there. In a refinement of this construction the original
normalized von Mangoldt sum tends to zero along the same cutoffs. The
example concerns a deliberately chosen irrational coefficient. The signed
reductions remain valid, with the full cancellation proof still open.

## Native source configuration

- Package directory `BKQRH_OZI` in randogelist/attack-on-stokes
- Target `+BKQRH_OZI.main:leanArts`
- The [Lake configuration](lakefile.toml) and [lock](lake-manifest.json)
  use Lean 4.33.0 and the same nine pinned Git dependencies as
  [BKQR_CERTIFICATE](../attack-on-zeta-odd/BKQR_CERTIFICATE/lakefile.toml).
- Three source directories in this checkout provide 28 selected modules.
  The paths cover the arithmetic-progression PNT from KTHETA_6N_ZETA5,
  the Zeta3Native Beukers proof from attack-on-zeta, and its integer-form
  lemma from Irrationality-operator. The imports share one Mathlib.
- [Density.lean](BKQRH_OZI/Spine/Density.lean) extracts density 1/φ(M).
  [Apery.lean](BKQRH_OZI/Spine/Apery.lean) uses the same PNT to obtain
  the denominator bound for Beukers. The portable entry point keeps
  these two results as explicit arguments.

## Earlier odd-zeta endpoints

[main.lean](BKQRH_ODD_ZETA_IRRATIONALITY/main.lean) exposes the following
candidate statements in namespace `BKQ`.

```lean
bkqrh_implies_odd_zeta :
  ProgressionWeyl → AperyAtThree → ZetaEnclosures →
  PrimeBKQRH →
  ∀ k : ℕ, 1 ≤ k → Irrational (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re

bkqrh_iff_stripRH_and_odd :
  ProgressionWeyl → AperyAtThree → ZetaEnclosures →
  (PrimeBKQRH ↔ StripRH ∧ AllOddIrrational)
```

The forward implication uses the BKQRH hypothesis on the prime-series
continuation. It needs the critical-line condition at just one disk zero.
The converse uses `ProgressionWeyl` together with
`StripRH` and `AllOddIrrational`. The two direct corollaries specialize
the forward implication to ζ(5) and ζ(7).

`PrimeBKQRH` requires the existence of a function B with the ordered prime
limits, both convergent Dirichlet sums for Re s > 2 and analytic continuation
on ℂ ∖ {1,2}. Every zero of B in 0 < Re s < 1 must have Re s = 1/2.
`StripRH` uses that same strip condition for the ordinary Riemann zeta
function. Neither conjecture is asserted as a fact.

## Testing a pair with exact arithmetic

[PairCheck.lean](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/PairCheck.lean)
defines `checkPair k j p q`. Internal row k represents order g = 2m+1,
where m = k+1. Internal level j uses (j+1)!. For a prime p put

    t(p) = p^(3m−1)(p−1) Σ_{1≤a<p} 1/a^g.

The test checks primality of p and q, the two congruences p ≡ q ≡ 1
modulo (j+1)!, and a strict gap greater than 1/5 between the two
phases modulo one. Everything in this Boolean test is rational or integral.

The input `CofinalPairs k` asks for a successful pair at some j ≥ J for
every natural J. The pair may change with J. The source derives
`irrational_of_cofinal_pairs` from this input alone. Under rationality a
single integer denominator works for the polynomial approximation.
Every sufficiently large factorial absorbs it. The model phases differ
by an integer and the two approximation errors tend to zero uniformly
over those progressions. This contradicts the strict gap.

In the opposite direction, `ProgressionWeyl` gives a limiting tent-kernel
average of 1/2 for each irrational row. If every pair had gap at most
1/5, its average at positive mass would be at least 3/5. This yields
`cofinal_pairs_iff`. The unbounded quantifier remains essential.

### Finite example

The primes 2161 = 3 · 6! + 1 and 6481 = 9 · 6! + 1 work simultaneously
at level j = 5 for the following rows. The intervals enclose the gap
between the phases, measured as distance to the nearest integer.

| k | Order | Lower bound | Upper bound |
| --- | --- | --- | --- |
| 0 | 3 | 0.223444 | 0.223445 |
| 1 | 5 | 0.234228 | 0.234229 |
| 2 | 7 | 0.415849 | 0.415850 |
| 3 | 9 | 0.300053 | 0.300054 |

These are external exact-arithmetic checks. They use rational summation
and a second calculation with the common denominator L^g, where L is
the least common multiple of 1 through 6480. For the latter, replace
each 1/a^g by the numerator (L/a)^g, multiply by the corresponding
phase multiplier and subtract the two integer numerators. With R the
least nonnegative residue modulo L^g, the gap is min(R,L^g−R)/L^g.
Primality was checked by trial division. The successful level covers
all smaller levels by divisibility. No unbounded family is supplied.

## Finite-prefix test

Let s be an actual zero of the prime continuation in the closed disk
of radius 0.22 around c = 0.67 + 14.15i. Suppose r is a certified reading
of its real part with |r − Re s| ≤ 4^(−K)/9. Under the prime and
disk inputs below, `odd_prefix_iff_measurement` gives the equivalence

    ζ(3), ζ(5), …, ζ(2K+1) are all irrational  ↔  r < 1/2 + 2·4^(−K).

| K | Maximum absolute error | Strict test | Last order covered |
| --- | --- | --- | --- |
| 2 | 1/144 | r < 5/8 | ζ(5) |
| 3 | 1/576 | r < 17/32 | ζ(7) |

The measurement theorems take an existing zero and its enclosure as
hypotheses. They use neither the critical-line assumption nor Apéry.
This package supplies no numerical enclosure of that zero. In particular,
a reading for the ordinary ζ zero cannot be substituted for a reading
for B. Failure of a prefix test detects at least one rational value in
the prefix without identifying its index.

To see the separation, put b = 4^(−K) and let d = 4ρ be four times the
total weight of rational rows. If the prefix contains no exception, the
tail bound gives d ≤ b. One exception in the prefix gives d ≥ 2b just
from the denominator-two term. The contraction factor 13/50 gives

    (200/189)d ≤ Re s − 1/2 ≤ (200/111)d.

Indeed for a parameter increment a ≥ 0 and zero displacement w,
|w − 4a/3| ≤ (13/50)|w|. Squaring gives
(189 Re w − 200a)(111 Re w − 200a) ≤ −20979 (Im w)².
Since 200/111 + 1/9 < 2 < 400/189 − 1/9, the measurement threshold
retains a strict gap on both sides.

## Harmonic tail construction

[TailExpansion.lean](BKQRH_ODD_ZETA_IRRATIONALITY/Spine/TailExpansion.lean)
supplies the proof `tailExpansion : TailExpansion` internally.
For N = 3m, multiply a first difference by x^N(x+1)^N. The term
x^d/x^N gives the numerator

    Δ_d = x^d(x+1)^N − (x+1)^d x^N.

Its degree is N+d−1 with coefficient N−d. Starting at d=m and descending
through d=0, multiply the residual by N−d and subtract its old leading
coefficient at N+d−1 times Δ_d. The result is an integer identity

    D x^(m−1)(x+1)^N = A(x)(x+1)^N − A(x+1)x^N + E(x)

with D positive, deg A ≤ m and deg E ≤ N−2. Telescoping the error shows
that D p^N Σ_{a≥p} a^(−g) − A(p) tends to zero. The actual multiplier
adds a factor 1−1/p. The final correction polynomial is A−A.divX,
since the remaining constant term divided by p vanishes.

Exact coefficient checks outside Lean covered m = 1 through 64, with
five evaluations per order. The first three corrections after division
by D are x/2, (3x²+3x−1)/12 and (2x³+4x²+x−7)/12 respectively.
The general proof is in the checked native dependency graph.

## Portable mathematical inputs

Internal indices k, n and j start at zero. Put m = k+1, g = 2m+1,
M(x) = x^(3m−1)(x−1), and e(x) = exp(2πix).

| Hypothesis | Required result |
| --- | --- |
| `ProgressionWeyl` | For every irrational α, each integer polynomial P of degree at most m, every positive integer D and every nonzero integer l, the unweighted prime mean of e(l(αM(p) − P(p)/D)) tends to zero on p ≡ 1 modulo lcm((j+1)!,g^(h+1)) for each fixed j,h. |
| `AperyAtThree` | Supply the established theorem that Re ζ(3) is irrational. It bounds d by 1/4 for the existence argument. |
| `ZetaEnclosures` | On ‖z‖ ≤ 1/4, bound each of ζ(c+z) − A(z) and ζ(c+z) − ζ(c+z−1) − J(z) in norm by 1/50000. The native entry point supplies this theorem. |

The alternative entry point `bkqrh_iff_of_prime_polynomials` obtains
`ProgressionWeyl` from two explicit hypotheses. `PrimePolynomialWeyl`
requires cancellation of e(Q(p)) over all primes for every real polynomial
of positive degree with irrational leading coefficient.
`FixedProgressionDensity` requires a positive limiting fraction of
primes congruent to one for each fixed positive modulus. The finite
character filter changes only the lower coefficients of Q. The native
source derives the density from the fixed-modulus PNT.

The earlier `PrimeLimitEvaluation` and `DiskBounds` are now intermediate
statements. The forward proof uses the existence of the ordered limits
inside `FromPrimePairs`. In a rational row the factorial eventually
absorbs the model denominator. Only those later progressions are needed
to identify the outer limit. This argument leaves independent existence
for early rational progressions open. In the converse every row is
irrational and the inner limit is supplied for every j.

## Reading the source

All modules below are in BKQRH_ODD_ZETA_IRRATIONALITY/Spine.

| Modules | Role |
| --- | --- |
| OZICore, OZIEnergy | Euler-product phases, weighted energy and individual modes |
| OZIEuler, OZIApprox, OZITransfer | Smooth numbers, scaled tail and transfer of all-prime means |
| OZIMonomial, OZIImplication | Monomial phases, denominator obstruction and forward implication |
| DiskTaylor, DiskEulerMaclaurin, DiskEMBounds | Cauchy tail, explicit approximant and its circle bound |
| DiskCertificate, DiskSamples | Remainder reduction, coefficient tests and sample margins |
| Core, PrimePairs | Original harmonic phase, whole-base valuation, finite pair averages, ordered limits and factorization |
| MassGrowth, PrimePerturbation, RationalPhase | Growing mass, vanishing phase errors, constant model characters on sufficiently late progressions |
| WeightLevels, LevelCount, WeightedCancellation | Geometric expansion by divisibility, level counts bounded by twice the mass, normalized moment error at most g^(−5H) after H levels |
| KernelCircle, KernelApprox, MomentTransfer, MomentLimits | Haar mean 1/(n+1), finite Fourier approximation, transfer to weighted pairs, identification of the outer limit |
| DifferenceDegree, DifferenceSolve | Polynomial pivots and integral first-difference identity |
| PolyGrowth, TailTelescoping, TailError, TailExpansion | Polynomial growth, scaled error and harmonic correction |
| ResidueFilter, PrimeRestriction, PrimePolynomial | Finite residue classes, change of normalization and reduction to prime polynomial cancellation |
| PairSeparation, PairCheck | Arithmetic gap criterion, rational test and cofinal levels |
| Arithmetic, FirstFrequency | Harmonic and prime phases, first-frequency test, reconstruction of every coefficient from the second one |
| Weights, Mass, Series, Continuation | Weight sum 1/4, exceptions, evaluation of both sums, analytic uniqueness |
| Polynomial, Enclosures, DiskReduction | Exact A, J and P tables, residual A−PJ, denominator lower bound 79/100, quotient error 1/20000, inner Cauchy and variation estimates |
| Disk, Implication, Evaluated | Contraction, functional-equation reflection, one-zero criterion and equivalence from evaluated pairs |
| Motion, PrefixMass, Prefix | Secant bounds, finite-prefix gap and stability under measurement error |

The first-frequency test uses cancellation of the squared modulus of
the normalized first prime moment for every fixed progression. It does
not require a continuation. The coefficient reconstruction uses an
existing ordered pair law. Neither test assumes the result of a finite
prime computation determines a limit.

## Source basis

- [Prime-pair definition and theorem](https://github.com/randogelist/BKQRH/tree/8e46a6fa385522cc7021e93bbe1dba593f99be40)
- [Disk estimates](https://github.com/randogelist/BKQRH/blob/8e46a6fa385522cc7021e93bbe1dba593f99be40/DISK.md)
- Companion BKQRH_ODD_ZETA_IRRATIONALITY_B-TIER.txt, sections 2–8 and Appendix A.
- Lean 4.33.0 and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

The source includes a dependency lock. Compiled outputs and cache stay on E:.
