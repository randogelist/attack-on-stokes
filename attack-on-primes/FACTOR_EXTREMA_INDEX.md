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

### 4. Rank reversal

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

### 5. Divisor Mellin reflection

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

### 6. Gibbs reflection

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

### 7. Prime-support semilattice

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

### 8. Coatom product laws

Files:

- [`FactorExtremaCoatomLaws.lean`](FactorExtremaCoatomLaws.lean)
- [`FactorExtremaCoatomLawsWorkCheck.lean`](FactorExtremaCoatomLawsWorkCheck.lean)

Principal endpoints:

```text
MAX_PROPER_FACTOR_MUL_EQ_SCALED_MAX
LEAST_PRIME_COATOM_MUL_EQ_SCALED_MIN
TROPICAL_COATOM_LAWS
```

### 9. Consolidated capstone

Files:

- [`FactorExtremaStructural.lean`](FactorExtremaStructural.lean)
- [`FactorExtremaStructuralWorkCheck.lean`](FactorExtremaStructuralWorkCheck.lean)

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
full product-of-exponent-chains lattice equivalence
odd divisor count iff square
product of all divisors
explicit uniform log-divisor variance
all Gibbs moment and entropy parity identities
rank-two equality characterization
successive tropical recovery of the ordered divisor spectrum
prime-support Mellin reflection rigidity
```

Prepared source is not final certification, database admission, or a claim
that the representations reduce factorization complexity.
