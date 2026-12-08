# FACTOR-EXTREMA MONSTER — WELL-FOUNDED DEPENDENCY AUDIT

Target: `FactorExtrema.Monster.MONSTER_THEOREM`  
Exact candidate source: `6a13f36af3d0f5a18ec4ecf802cf45c807999c07`  
Classification: `STATIC_DEPENDENCY_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Receiver-free public import chain

The exact project chain begins:

```text
FactorExtremaMonsterConcrete
  -> FactorExtremaMonsterWellFounded
      -> FactorExtremaMonsterSemantics
          -> FactorExtremaStructural
```

None of these four modules imports `FactorExtremaMonsterSpine`.  The public
root therefore has no `MonsterSpecification`, gate typeclass, generic receiver,
or dummy specification in its transitive project import path.

The generic receiver remains in the separate compatibility direction:

```text
FactorExtremaMonsterReceiverCompatibility
  -> FactorExtremaMonsterConcrete
  +  FactorExtremaMonsterSpine
```

## 2. Public theorem route

The public declaration is:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
    {n : Nat} (hn : 1 < n) :
    FactorExtrema.Monster.ConcreteMonsterPackage n
```

It is an alias of the direct theorem:

```lean
FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
```

whose six fields are supplied by:

```text
FactorExtrema.STRUCTURAL_FACTOR_EXTREMA
FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
```

No theorem-equivalent premise, selected integer, free assembly implication,
gate-class argument, or arbitrary specification is consumed.

## 3. Strict descent contract

The strengthened multiplicative witness contains two complete ordered paths.
For every recorded transition it proves:

```text
factor is prime
0 < next
factor * next = current
next < current
Omega(next) = Omega(current) - 1
```

It also proves:

```text
residuals = map step.current steps ++ [1]
initial residual = n
terminal residual = 1
every residual divides n
number of steps = Omega n
variation = Omega n
```

The least path is nondecreasing in its prime labels; the greatest path is
nonincreasing; their factor lists are permutations.

## 4. Pinned foundation audit

The package requires `NativeMathlib433`, whose source record fixes:

```text
Lean:    leanprover/lean4:v4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
Sources: LeanCutout/NativeMathlib/MMSMFoundation
```

The nontrivial API applications in the well-founded layer match the pinned
source signatures:

```lean
ArithmeticFunction.cardFactors_mul
    (m0 : m != 0) (n0 : n != 0) :
    Omega (m * n) = Omega m + Omega n

ArithmeticFunction.cardFactors_apply_prime
    (hp : p.Prime) : Omega p = 1

lt_mul_of_one_lt_left
    (hb : 0 < b) (h : 1 < a) : b < a * b
```

The source uses these with:

```text
m = step.factor
n = step.next
hb = positivity of the next suffix product
h  = primality-implied 1 < step.factor
```

After rewriting `factor * next = current`, the two card-factor identities give

```text
Omega(current) = 1 + Omega(next),
```

from which natural-number arithmetic yields the exact rank decrement.

## 5. Static proof-surface audit

The new source files contain no `sorry`, `admit`, `unsafe`, or explicit
`axiom` declaration.  The principal proofs are constructive finite-list or
natural-number arguments:

```text
primeList_prod_pos
peelSteps_currents_append_one
peelStep_next_pos_of_prime_factors
peelStep_next_lt_current_of_prime_factors
peelStep_rank_drop_of_prime_factors
wellFoundedPeelPath
wellFoundedMultiplicativeBVDescentWitness
```

This inspection does not establish elaboration, compiled dependency closure,
or an axiom result.

## 6. Native requests

Full public-root work check:

```text
request = monster-well-founded-6a13f36a-e01-r1
source  = 6a13f36af3d0f5a18ec4ecf802cf45c807999c07
package = attack-on-primes
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
worker  = leaner-e-01
```

Isolated strict-descent work check:

```text
request = monster-well-founded-isolated-6a13f36a-e01-r1
source  = 6a13f36af3d0f5a18ec4ecf802cf45c807999c07
package = attack-on-primes
target  = +FactorExtremaMonsterWellFoundedWorkCheck:leanArts
worker  = leaner-e-01
```

The isolated request localizes failures in the strict transition layer.  It
does not replace the full public-root request.

## 7. Remaining certification boundary

Promotion requires all of:

1. exact request/source/package/target/worker binding;
2. native `FINISHED` state;
3. native exit code `0` for the public-root target;
4. expected declaration output;
5. complete accepted `#print axioms` output;
6. no `sorryAx` or project research axiom;
7. semantic and dependency audit acceptance;
8. exact passing-revision freeze;
9. separate final-certification authority record;
10. database admission and publication only through their own evidence paths.

Missing, stale, differently bound, or inaccessible observations remain
`UNKNOWN`.  Native exit zero alone is a work pass, not final certification.
