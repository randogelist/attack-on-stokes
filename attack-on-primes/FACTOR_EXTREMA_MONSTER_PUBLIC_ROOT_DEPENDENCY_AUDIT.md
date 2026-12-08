# FACTOR-EXTREMA MONSTER — PUBLIC ROOT DEPENDENCY AUDIT

Target: `FactorExtrema.Monster.MONSTER_THEOREM`  
Exact native-candidate source: `1f50cf86b93379f4e2d80b015c7dd4bf79abf047`  
Classification: `STATIC_DEPENDENCY_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Public-name split

```text
MONSTER_THEOREM_FROM_GATES
  = generic five-instance receiver

MONSTER_THEOREM
  = unconditional concrete five-gate package

MONSTER_THEOREM_CONCRETE
  = compatibility alias of MONSTER_THEOREM
```

The public theorem therefore has no gate instances or specification as
external parameters.  Its only mathematical input is `hn : 1 < n`.

## 2. Import boundary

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

The public root imports no Mersenne-specific Monster theorem, selected record,
shortened-primality harness, Sieg-und-Heil module, or separate conjectural
research receiver.

## 3. Gate dependency roots

Least-prime peel:

```text
Nat.minFac_prime
minFac_mul_maxProperFactor
maxProperFactor_lt
Stripping.leastPrime_strip_factorization
Rank.omega_maxProperFactor
```

Greatest-prime peel:

```text
maxPrimeFactor_prime
maxPrimeFactor_mul_leastPrimeCoatom
leastPrimeCoatom_lt
Stripping.greatestPrime_strip_factorization
Rank.omega_leastPrimeCoatom
```

Multiplicative discrete bounded descent:

```text
PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS
CoatomLaws.TROPICAL_COATOM_LAWS
Stripping.CANONICAL_STRIPPING_PACKAGE
```

Arithmetic-geometric spectral bridge:

```text
Mellin.MELLIN_EXTREMA_DUALITY
Mellin.GIBBS_COMPLEMENT_DUALITY
Mellin.MOMENT_ENTROPY_DUALITY
```

Explicit collapse:

```text
PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER
PrimeSupport.primeSupportWidth_eq_zero_iff_primePower
RankTwo.MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO
```

Structural assembly:

```text
STRUCTURAL_FACTOR_EXTREMA
MONSTER_THEOREM_FROM_GATES
```

Every concrete gate instance is discharged by a theorem in this list.

## 4. Premise audit

The public root is:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
  {n : Nat} (hn : 1 < n) : ConcreteMonsterPackage n
```

It consumes no:

```text
- gate typeclass argument;
- arbitrary MonsterSpecification;
- theorem-equivalent hypothesis;
- free assembly implication;
- selected numerical instance;
- dummy gate;
- computational-compression premise;
- global assertion that every n is prime, a prime power, or rank two.
```

Prime-power and rank-two conclusions are exact equivalences or conditional
criteria.  The “bounded descent” gate is explicitly discrete: finite ordered
stripping of length `Ω n` plus multiplicative tropical laws.

## 5. Work-check boundary

The exact submitted module is:

```text
attack-on-primes/FactorExtremaMonsterConcreteWorkCheck.lean
```

It checks and prints axioms for all five gate proofs, the specialized receiver,
the promoted public root, and the compatibility alias.

Immutable binding:

```text
request = monster-public-root-1f50cf86-e01-r1
source  = 1f50cf86b93379f4e2d80b015c7dd4bf79abf047
package = attack-on-primes
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
worker  = leaner-e-01
```

## 6. Remaining evidence

Static inspection found no `sorry`, `admit`, `unsafe`, or explicit `axiom`
declaration in the new source.  Native review must still establish:

1. exact binding match;
2. `FINISHED` with exit code `0`;
3. expected declaration output;
4. complete acceptable `#print axioms` output;
5. no `sorryAx` or project research axiom;
6. final certification separate from the work pass.

Unknown or differently bound observations cannot promote the theorem.
