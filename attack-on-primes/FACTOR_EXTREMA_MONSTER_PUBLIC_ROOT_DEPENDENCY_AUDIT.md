# FACTOR-EXTREMA MONSTER — PUBLIC ROOT DEPENDENCY AUDIT

Target: `FactorExtrema.Monster.MONSTER_THEOREM`  
Exact native-candidate source: `fc795a09c30b05a5c560f8a81a29979d8d9832d7`  
Classification: `STATIC_DEPENDENCY_AND_SEMANTIC_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Public-name split

```text
MONSTER_THEOREM_FROM_GATES
  = generic five-instance receiver

MONSTER_THEOREM
  = unconditional concrete five-gate package

MONSTER_THEOREM_CONCRETE
  = compatibility alias of MONSTER_THEOREM
```

The public theorem has no gate instance or specification as an external
parameter. Its only mathematical input is `hn : 1 < n`.

## 2. Import boundary

```text
FactorExtremaMonsterConcrete
  -> FactorExtremaMonsterSemantics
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

## 3. Explicit descent semantics

`FactorExtremaMonsterSemantics` introduces:

```text
suffixProducts
IsMultiplicativePeel
PeelPath
leastPeelPath
greatestPeelPath
MultiplicativeBVDescentWitness
```

For a factor list `[p1,...,pk]`, `suffixProducts` is

```text
[p1*...*pk, p2*...*pk, ..., pk, 1].
```

The proved invariants are:

```text
all factors prime;
factor product = n;
factor count = Omega(n);
residual count = Omega(n)+1;
first residual = n;
every residual divides n;
recursive multiplicative peel certificate;
least-prime-first factors sorted increasingly;
greatest-prime-first factors sorted decreasingly;
both paths carry the same factor multiset;
both discrete variations equal Omega(n).
```

Thus the BV gate is not merely the existence of a finite factor list. It now
contains explicit residual-divisor paths and an exact finite variation
identity. No continuous analytic BV claim is made.

## 4. Gate dependency roots

Least-prime peel:

```text
Nat.minFac_prime
minFac_mul_maxProperFactor
maxProperFactor_lt
Stripping.leastPrime_strip_factorization
Rank.omega_maxProperFactor
leastPeelPath
```

Greatest-prime peel:

```text
maxPrimeFactor_prime
maxPrimeFactor_mul_leastPrimeCoatom
leastPrimeCoatom_lt
Stripping.greatestPrime_strip_factorization
Rank.omega_leastPrimeCoatom
greatestPeelPath
```

Multiplicative discrete bounded variation:

```text
PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS
CoatomLaws.TROPICAL_COATOM_LAWS
multiplicativeBVDescentWitness
```

Arithmetic-geometric spectral bridge:

```text
ArithmeticGeometrySpectralBridge
Mellin.MELLIN_EXTREMA_DUALITY
Mellin.GIBBS_COMPLEMENT_DUALITY
Mellin.MOMENT_ENTROPY_DUALITY
```

Explicit collapse map and readout:

```text
collapseCoordinates
PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER
PrimeSupport.primeSupportWidth_eq_zero_iff_primePower
RankTwo.MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO
```

Structural assembly:

```text
STRUCTURAL_FACTOR_EXTREMA
MONSTER_THEOREM_FROM_GATES
```

Every concrete gate instance is discharged by a theorem or explicit structure
construction in this chain.

## 5. Premise audit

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
criteria. The collapse coordinates are definitionally
`(minFac n, maxPrimeFactor n, Omega n)`.

## 6. Work-check boundary

The exact submitted module is:

```text
attack-on-primes/FactorExtremaMonsterConcreteWorkCheck.lean
```

It checks and prints axioms for the suffix-product divisor theorem, recursive
peel certificate, both path constructors, the BV witness, all five gate proofs,
the specialized receiver, the public root, and the compatibility alias.

Immutable binding:

```text
request = monster-bv-semantics-fc795a09-e01-r1
source  = fc795a09c30b05a5c560f8a81a29979d8d9832d7
package = attack-on-primes
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
worker  = leaner-e-01
```

Scheduler publication:

```text
c4ab103438d0f0cde3f487580f0628bf946d0453
```

## 7. Remaining evidence

Static inspection found no `sorry`, `admit`, `unsafe`, or explicit `axiom`
declaration in the strengthened semantic and concrete source files. Native
review must still establish:

1. exact binding match;
2. `FINISHED` with exit code `0`;
3. expected declaration output;
4. complete acceptable `#print axioms` output;
5. no `sorryAx` or project research axiom;
6. semantic and dependency audit acceptance;
7. final certification separate from the work pass.

Unknown or differently bound observations cannot promote the theorem.
