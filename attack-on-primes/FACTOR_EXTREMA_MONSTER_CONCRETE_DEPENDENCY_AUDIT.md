# FACTOR-EXTREMA MONSTER — DEPENDENCY AND PREMISE AUDIT

Target: `FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE`  
Exact native-candidate source: `5a90bd7fbed82643c77cfb60a6b04a73e1a41205`  
Classification: `STATIC_DEPENDENCY_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Import boundary

```text
FactorExtremaMonsterConcrete
  -> FactorExtremaMonsterSpine
      -> FactorExtremaStructural
          -> DivisorComplement
          -> FactorExtrema
          -> FactorExtremaCoatomLaws
          -> FactorExtremaDivisorProduct
          -> FactorExtremaExponentBox
          -> FactorExtremaGibbs
          -> FactorExtremaLattice
          -> FactorExtremaMellin
          -> FactorExtremaMoments
          -> FactorExtremaOrbit
          -> FactorExtremaPrimeSupport
          -> FactorExtremaRank
          -> FactorExtremaRankTwo
          -> FactorExtremaStripping
```

The concrete module imports no Mersenne-specific Monster theorem, selected
record, shortened-primality harness, Sieg-und-Heil package, or external
research-gate receiver.

## 2. Least-prime peel dependencies

```text
Nat.minFac_prime
FactorExtrema.minFac_mul_maxProperFactor
FactorExtrema.maxProperFactor_lt
FactorExtrema.Stripping.leastPrime_strip_factorization
FactorExtrema.Rank.omega_maxProperFactor
```

These prove primality of the selected atom, exact reconstruction, strict
remainder descent, one-coordinate factorization descent, and rank descent.

## 3. Greatest-prime peel dependencies

```text
FactorExtrema.maxPrimeFactor_prime
FactorExtrema.maxPrimeFactor_mul_leastPrimeCoatom
FactorExtrema.leastPrimeCoatom_lt
FactorExtrema.Stripping.greatestPrime_strip_factorization
FactorExtrema.Rank.omega_leastPrimeCoatom
```

This is the exact dual of the least-prime peel.

## 4. Multiplicative bounded-descent dependencies

```text
FactorExtrema.PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS
FactorExtrema.CoatomLaws.TROPICAL_COATOM_LAWS
FactorExtrema.Stripping.CANONICAL_STRIPPING_PACKAGE
```

The term “bounded descent” is fixed to a discrete statement: two finite
ordered stripping paths, each of length `Ω n`, together with the multiplicative
min/max laws for atoms and scaled max/min laws for coatoms.  No analytic or
continuous BV assertion is imported by name.

## 5. Arithmetic-geometric spectral dependencies

```text
FactorExtrema.Mellin.MELLIN_EXTREMA_DUALITY
FactorExtrema.Mellin.GIBBS_COMPLEMENT_DUALITY
FactorExtrema.Mellin.MOMENT_ENTROPY_DUALITY
```

These are finite divisor-sum identities.  They supply exact Mellin reflection,
kernel gauge equivalence, normalized Gibbs transport, expectation reflection,
centered-moment parity, variance reflection, and entropy reflection.

## 6. Explicit-collapse dependencies

```text
FactorExtrema.PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER
FactorExtrema.PrimeSupport.primeSupportWidth_eq_zero_iff_primePower
FactorExtrema.RankTwo.MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO
```

The first two identify one-point prime support.  The third is invoked only
under the explicit composite hypothesis and characterizes rank two.

## 7. Structural and receiver assembly

```text
FactorExtrema.STRUCTURAL_FACTOR_EXTREMA
FactorExtrema.Monster.MONSTER_THEOREM
```

`STRUCTURAL_FACTOR_EXTREMA` constructs the pre-existing structural package.
The generic receiver merely stores that package and the five supplied gate
proofs.  The concrete specialization supplies every gate by a theorem above;
there is no free implication from the gates to an unrelated target and no
sixth assembly premise.

## 8. Premise audit

The root has only:

```text
n : Nat
hn : 1 < n
```

It consumes no:

```text
- theorem-equivalent hypothesis;
- selected numerical instance;
- computational-compression assumption;
- dummy gate;
- external spectral conjecture;
- free assembly map;
- assumption that all integers are prime powers or rank two.
```

The prime-power and rank-two conclusions are equivalences or conditional
criteria, not global assertions that their right-hand sides hold.

## 9. Native evidence still required

Static source inspection found no `sorry`, `admit`, `unsafe`, or explicit
`axiom` declaration in the concrete source.  This does not establish
elaboration or transitive axiom freedom.

The exact Worker-1 request must still supply:

```text
request = monster-concrete-5a90bd7f-e01-r1
source  = 5a90bd7fbed82643c77cfb60a6b04a73e1a41205
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
worker  = leaner-e-01
```

Required evidence is `FINISHED`, exit code `0`, complete declaration output,
and acceptable `#print axioms` output.  A work pass remains distinct from
final certification, database admission, and binary publication.
