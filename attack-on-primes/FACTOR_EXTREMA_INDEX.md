# FACTOR EXTREMA PACKAGE INDEX

Branch: `main`  
Target: B-Tier structural arithmetic with prepared Lean source  
Package: `attack-on-primes`

The package distinguishes four canonical endpoints for every `n > 1`:

```text
least prime atom       p₋(n) = Nat.minFac n
greatest prime atom    p₊(n) = maxPrimeFactor n
least prime coatom     c₋(n) = n / p₊(n)
greatest prime coatom  c₊(n) = n / p₋(n)
```

The term `maxfac` is therefore intentionally avoided unless it is qualified as
`maxPrimeFactor` or `maxProperFactor`.

## Prepared source layers

### 1. Endpoint geometry

Files:

- [`FactorExtrema.lean`](FactorExtrema.lean)
- [`FactorExtremaWorkCheck.lean`](FactorExtremaWorkCheck.lean)

Principal endpoints:

```text
minFac_mul_maxProperFactor
MAX_PROPER_FACTOR_CHARACTERIZATION
maxPrimeFactor_isGreatestPrimeAtom
extremal_prime_coatoms
canonicalFactorCorners
```

### 2. Divisor-complement anti-equivalence

Files:

- [`DivisorComplement.lean`](DivisorComplement.lean)
- [`DivisorComplementWorkCheck.lean`](DivisorComplementWorkCheck.lean)

Principal endpoints:

```text
complement
complement_involutive
complement_dvd_iff
complement_leastAtom
complement_greatestAtom
DIVISOR_COMPLEMENT_SELF_DUALITY
```

### 3. Complement orbit and square fixed point

Files:

- [`FactorExtremaOrbit.lean`](FactorExtremaOrbit.lean)
- [`FactorExtremaOrbitWorkCheck.lean`](FactorExtremaOrbitWorkCheck.lean)

Principal endpoints:

```text
complement_fixed_iff_square
complement_fixed_exists_iff_square
complement_fixed_unique
square_root_is_unique_fixed
COMPLEMENT_ORBIT_STRUCTURE
```

### 4. Divisor-count parity and divisor product

Files:

- [`FactorExtremaDivisorProduct.lean`](FactorExtremaDivisorProduct.lean)
- [`FactorExtremaDivisorProductWorkCheck.lean`](FactorExtremaDivisorProductWorkCheck.lean)

Complement orbits yield the exact finite arithmetic of the divisor set: the
cardinality is odd exactly for squares, the product has square
`n ^ n.divisors.card`, and the usual square/nonsquare product formulas are
exposed separately.

Principal endpoints:

```text
odd_card_divisors_iff_support_even
ODD_CARD_DIVISORS_IFF_SQUARE
DIVISOR_PRODUCT_SQUARE
divisorProduct_of_even_card
DIVISOR_PRODUCT_OF_NONSQUARE
DIVISOR_PRODUCT_OF_SQUARE_ROOT
DIVISOR_ORBIT_ARITHMETIC
```

### 5. Divisor exponent box

Files:

- [`FactorExtremaExponentBox.lean`](FactorExtremaExponentBox.lean)
- [`FactorExtremaExponentBoxWorkCheck.lean`](FactorExtremaExponentBoxWorkCheck.lean)

The divisor set is identified with the finite Finsupp interval

```text
{f : ℕ →₀ ℕ // f ≤ n.factorization}.
```

This is the exact finite product-of-coordinate-chains model; coordinates
outside `n.primeFactors` are forced to zero.

Principal endpoints:

```text
divisorEquivExponentBox
coordinate_le
support_subset_primeFactors
divisor_dvd_iff_coordinate_le
complement_coordinate
DIVISOR_CARD_EQ_EXPONENT_BOX_PRODUCT
ONE_COORDINATE_BOX_IFF_PRIME_POWER
DIVISOR_EXPONENT_BOX_STRUCTURE
```

### 6. Divisor lattice coordinates

Files:

- [`FactorExtremaLattice.lean`](FactorExtremaLattice.lean)
- [`FactorExtremaLatticeWorkCheck.lean`](FactorExtremaLatticeWorkCheck.lean)

The divisor equivalence is bundled as a relation isomorphism from divisibility
to pointwise exponent order. GCD and LCM become coordinatewise infimum and
supremum; complementation is subtraction from the top factorization vector.

Principal endpoints:

```text
divisorDvdRelIsoExponentBox
gcdDivisor
lcmDivisor
gcd_coordinate
lcm_coordinate
one_coordinate
self_coordinate
complement_coordinate
DIVISOR_LATTICE_COORDINATE_STRUCTURE
```

### 7. Rank reversal

Files:

- [`FactorExtremaRank.lean`](FactorExtremaRank.lean)
- [`FactorExtremaRankWorkCheck.lean`](FactorExtremaRankWorkCheck.lean)

Principal endpoints:

```text
omega_add_omega_complement
omega_complement
omega_maxProperFactor
omega_leastPrimeCoatom
RANK_SLICE_CARD_PALINDROMY
DIVISOR_RANK_PALINDROMY
```

### 8. Rank-two extremal characterization

Files:

- [`FactorExtremaRankTwo.lean`](FactorExtremaRankTwo.lean)
- [`FactorExtremaRankTwoWorkCheck.lean`](FactorExtremaRankTwoWorkCheck.lean)

For composite `n`, the least and greatest prime factors satisfy

```text
n.minFac * maxPrimeFactor n ≤ n.
```

Equality holds exactly at factor rank two:

```text
n.minFac * maxPrimeFactor n = n ↔ Ω n = 2.
```

This includes both products of two distinct primes and prime squares.

Principal endpoints:

```text
leastPrimeCoatom_eq_one_iff_prime
two_le_leastPrimeCoatom_of_composite
maxPrimeFactor_lt_of_composite
MIN_MAX_PRIME_PRODUCT_LE
MAX_PROPER_FACTOR_EQ_MAX_PRIME_OF_OMEGA_EQ_TWO
MIN_MAX_PRIME_PRODUCT_EQ_OF_OMEGA_EQ_TWO
OMEGA_EQ_TWO_OF_MIN_MAX_PRIME_PRODUCT_EQ
MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO
RANK_TWO_EXTREMA_PACKAGE
```

### 9. Canonical stripping paths

Files:

- [`FactorExtremaStripping.lean`](FactorExtremaStripping.lean)
- [`FactorExtremaStrippingWorkCheck.lean`](FactorExtremaStrippingWorkCheck.lean)

The least-prime stripping direction is represented by
`Nat.primeFactorsList`; reversing that list gives the greatest-prime stripping
order. Both lists have length `Ω(n)`, multiply to `n`, consist only of primes,
and recover the same multiset in opposite monotone orders.

Principal endpoints:

```text
ascendingFactors
descendingFactors
ascendingFactors_cons
ascendingFactors_prod
descendingFactors_prod
leastPrime_strip_factorization
greatestPrime_strip_factorization
leastPrimeStripStep
greatestPrimeStripStep
CANONICAL_STRIPPING_PACKAGE
```

### 10. Divisor Mellin reflection

Files:

- [`FactorExtremaMellin.lean`](FactorExtremaMellin.lean)
- [`FactorExtremaMellinWorkCheck.lean`](FactorExtremaMellinWorkCheck.lean)

Principal endpoints:

```text
DIVISOR_MELLIN_REFLECTION
CENTERED_DIVISOR_MELLIN_EVEN
PROPER_NONTRIVIAL_MELLIN_DUALITY
MAX_PROPER_MIN_FACTOR_KERNEL_GAUGE
MELLIN_EXTREMA_DUALITY
```

### 11. Gibbs reflection

Files:

- [`FactorExtremaGibbs.lean`](FactorExtremaGibbs.lean)
- [`FactorExtremaGibbsWorkCheck.lean`](FactorExtremaGibbsWorkCheck.lean)

Principal endpoints:

```text
divisorMellin_pos
gibbsMass_sum_one
GIBBS_MASS_COMPLEMENT
LOG_DIVISOR_EXPECTATION_REFLECTION
LOG_DIVISOR_EXPECTATION_ZERO
GIBBS_COMPLEMENT_DUALITY
```

### 12. Centered moments, variance, and entropy

Files:

- [`FactorExtremaMoments.lean`](FactorExtremaMoments.lean)
- [`FactorExtremaMomentsWorkCheck.lean`](FactorExtremaMomentsWorkCheck.lean)

Complementation negates the centered log coordinate and transports the
`s`-Gibbs law to the `(-s)`-law. Hence the `k`th centered moment acquires the
factor `(-1)^k`; the true variance and canonical entropy are even in `s`.
At `s=0`, all odd centered moments vanish and the variance is given by an
exact uniform finite-average formula.

Principal endpoints:

```text
centeredLog_complement
CENTERED_MOMENT_REFLECTION
centeredMoment_even_reflection
centeredMoment_odd_reflection
CENTERED_MOMENT_ZERO_ODD
CENTERED_MOMENT_ZERO_EQ_AVERAGE
LOG_DIVISOR_VARIANCE_REFLECTION
UNIFORM_LOG_DIVISOR_VARIANCE_FORMULA
LOG_DIVISOR_MELLIN_REFLECTION
GIBBS_ENTROPY_REFLECTION
GIBBS_ENTROPY_ZERO
MOMENT_ENTROPY_DUALITY
```

### 13. Prime-support semilattice

Files:

- [`FactorExtremaPrimeSupport.lean`](FactorExtremaPrimeSupport.lean)
- [`FactorExtremaPrimeSupportWorkCheck.lean`](FactorExtremaPrimeSupportWorkCheck.lean)

Principal endpoints:

```text
MINFAC_MUL_EQ_MIN
MAX_PRIME_FACTOR_MUL_EQ_MAX
endpoints_pow
MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER
primeSupportWidth_eq_zero_iff_primePower
TROPICAL_PRIME_SUPPORT_LAWS
```

### 14. Coatom product laws

Files:

- [`FactorExtremaCoatomLaws.lean`](FactorExtremaCoatomLaws.lean)
- [`FactorExtremaCoatomLawsWorkCheck.lean`](FactorExtremaCoatomLawsWorkCheck.lean)

Principal endpoints:

```text
MAX_PROPER_FACTOR_MUL_EQ_SCALED_MAX
LEAST_PRIME_COATOM_MUL_EQ_SCALED_MIN
TROPICAL_COATOM_LAWS
```

### 15. Consolidated capstone

Files:

- [`FactorExtremaStructural.lean`](FactorExtremaStructural.lean)
- [`FactorExtremaStructuralWorkCheck.lean`](FactorExtremaStructuralWorkCheck.lean)

The pointwise capstone now includes divisor self-duality, square orbit
structure, divisor-count parity, exact divisor-product formulas, exponent-box
geometry, divisibility/gcd/lcm coordinates, rank palindromy, the rank-two
extremal equality criterion, both canonical stripping orders, Mellin/Gibbs
reflection, all centered-moment parity, variance/entropy reflection,
four-corner geometry, and the prime-power collapse criterion.

Capstones:

```lean
FactorExtrema.STRUCTURAL_FACTOR_EXTREMA
    {n : ℕ} (hn : 1 < n) :
    FactorExtrema.StructuralFactorPackage n
```

```lean
FactorExtrema.UNIVERSAL_STRUCTURAL_FACTOR_THEORY :
    FactorExtrema.UniversalStructuralFactorTheory
```

## Analytical documents

- [`FACTOR_EXTREMA_STRUCTURE.md`](FACTOR_EXTREMA_STRUCTURE.md): divisor
  lattice, four corners, stripping chains, Mellin reflection, kernel gauge,
  smooth/rough interpretation, and the structural source map.
- [`FACTOR_EXTREMA_THERMODYNAMICS.md`](FACTOR_EXTREMA_THERMODYNAMICS.md):
  complement orbits, rank palindromy, uniform log-divisor variance, Gibbs
  factorization, entropy reflection, coatom product laws, spectral gaps,
  tropical deflation, and prime-support reflection rigidity.

## Prepared-source boundary

The Lean files above are statically prepared source. No Lean, Lake, or kernel
command was run in the assistant workspace. No native WSL-Leaner worker was
assigned to these targets. Compilation and theorem-level axiom readout remain
unobserved.

The following deeper statements remain B-Tier targets unless separately
promoted into source and compiled:

```text
prime-factor closed form for uniform log-divisor variance
higher cumulant factorization over prime coordinates
fully recursive divisor-valued stripping-chain objects
successive tropical recovery of the ordered divisor spectrum
prime-support Mellin reflection rigidity
```

Prepared source is not final certification, database admission, or a claim
that the representations reduce factorization complexity.
