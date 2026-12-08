# FACTOR-EXTREMA MONSTER — DIRECT TERMINAL DEPENDENCY AUDIT

Target: `FactorExtrema.Monster.MONSTER_THEOREM`  
Exact source under review: `0a49f9012cc3f597af30bd43f8958bd7fa5785c8`  
Classification: `STATIC_DEPENDENCY_AUDIT_NOT_NATIVE_CERTIFICATION`

## Public proof route

The public declaration is definitionally routed through:

```text
MONSTER_THEOREM
  -> MONSTER_THEOREM_DIRECT
      -> STRUCTURAL_FACTOR_EXTREMA
      -> LEAST_PRIME_PEEL_GATE_PROOF
      -> GREATEST_PRIME_PEEL_GATE_PROOF
      -> MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
      -> ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
      -> EXPLICIT_COLLAPSE_GATE_PROOF
```

It does not invoke typeclass search, `MONSTER_THEOREM_FROM_GATES`, or an
arbitrary `MonsterSpecification`. The receiver specialization remains a
separate cross-check:

```text
MONSTER_THEOREM_FROM_CONCRETE_RECEIVER
```

## Project import chain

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

The chain imports no Mersenne-specific Monster root, selected numerical record,
shortened primality harness, Sieg-und-Heil module, or unrelated conjectural
receiver.

## Semantic dependency roots

The complete descent objects are constructed from the existing ordered prime-
factor lists:

```text
Stripping.ascendingFactors
Stripping.descendingFactors
Stripping.ascendingFactors_prod
Stripping.descendingFactors_prod
Stripping.ascendingFactors_length
Stripping.descendingFactors_length
Stripping.ascendingFactors_sorted
Stripping.descendingFactors_sorted
Stripping.descendingFactors_perm_ascending
```

The new semantic layer adds only explicit finite data and proofs:

```text
suffixProducts
IsMultiplicativePeel
MultiplicativePeelStep
peelSteps
PeelPath
leastPeelPath
greatestPeelPath
MultiplicativeBVDescentWitness
```

Every transition stores the equation

```text
factor * next = current
```

and every path stores:

```text
start = n
end = 1
step count = Ω n
variation = Ω n
every factor prime
every residual divides n
```

## Gate roots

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

Bounded descent:

```text
PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS
CoatomLaws.TROPICAL_COATOM_LAWS
multiplicativeBVDescentWitness
```

Spectral bridge:

```text
Mellin.MELLIN_EXTREMA_DUALITY
Mellin.GIBBS_COMPLEMENT_DUALITY
Mellin.MOMENT_ENTROPY_DUALITY
```

Collapse readout:

```text
PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER
PrimeSupport.primeSupportWidth_eq_zero_iff_primePower
RankTwo.MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO
```

## Premise boundary

The public root has exactly:

```lean
{n : ℕ} (hn : 1 < n)
```

It consumes no gate instance, arbitrary specification, theorem-equivalent
hypothesis, free assembly implication, dummy inhabitant, selected number, or
computational-compression premise. “Bounded variation” denotes exact finite
multiplicative step count; no continuous BV theorem is claimed.

## Native boundary

The immutable request is:

```text
request = monster-direct-terminal-0a49f901-e01-r1
source  = 0a49f9012cc3f597af30bd43f8958bd7fa5785c8
package = attack-on-primes
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
worker  = leaner-e-01
```

Static inspection does not establish elaboration or transitive axiom freedom.
Promotion still requires the exact `FINISHED` receipt, exit code `0`, complete
declaration and axiom readouts, no `sorryAx` or research axiom, exact passing-
revision freeze, and separate final certification.
