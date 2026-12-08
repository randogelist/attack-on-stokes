# FACTOR-EXTREMA MONSTER — STANDALONE PUBLIC-ROOT AUDIT

Branch: `main`  
Target: `FactorExtrema.Monster.MONSTER_THEOREM`  
Exact native candidate: `498dc5474d2e7bc46fdb583f29804c0bb2eab7a4`  
Classification: `STATIC_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Receiver-free public import chain

The public theorem is declared in:

```text
FactorExtremaMonsterConcrete.lean
```

Its exact transitive project chain begins:

```text
FactorExtremaMonsterConcrete
  -> FactorExtremaMonsterSemantics
      -> FactorExtremaStructural
```

Neither `FactorExtremaMonsterConcrete` nor
`FactorExtremaMonsterSemantics` imports `FactorExtremaMonsterSpine`.
Therefore the public theorem module has no `MonsterSpecification`, gate class,
or generic receiver in its import chain.

The generic architecture is isolated in:

```text
FactorExtremaMonsterSpine.lean
FactorExtremaMonsterReceiverCompatibility.lean
```

with the compatibility chain:

```text
FactorExtremaMonsterReceiverCompatibility
  -> FactorExtremaMonsterConcrete
  -> FactorExtremaMonsterSpine
```

This direction prevents the receiver from flowing back into the public root.

## 2. Direct theorem route

The public theorem is:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
    {n : ℕ} (hn : 1 < n) :
    FactorExtrema.Monster.ConcreteMonsterPackage n
```

and is defined through:

```lean
FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
```

The direct root consumes exactly:

```text
FactorExtrema.STRUCTURAL_FACTOR_EXTREMA
FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
```

It consumes no typeclass instance, arbitrary specification, free assembly map,
dummy gate, selected integer, or theorem-equivalent premise.

## 3. Concrete semantic objects

The public root contains explicit semantics for the formerly abstract gate
phrases:

```text
suffixProducts
IsMultiplicativePeel
MultiplicativePeelStep
peelSteps
PeelPath
leastPeelPath
greatestPeelPath
MultiplicativeBVDescentWitness
ArithmeticGeometrySpectralBridge
CollapseCoordinates
collapseCoordinates
```

Every ordered path starts at `n`, ends at `1`, has exactly `Ω n` transitions,
and every transition carries a prime factor with the equation

```text
factor * next = current.
```

The least path is nondecreasing in its prime factors; the greatest path is
nonincreasing; both carry the same prime-factor multiset.

## 4. Separate compatibility route

`FactorExtremaMonsterReceiverCompatibility.lean` defines:

```lean
concreteSpecification
MONSTER_THEOREM_CONCRETE_RECEIVER
MONSTER_THEOREM_FROM_CONCRETE_RECEIVER
MONSTER_THEOREM_RECEIVER_EQ_DIRECT
```

This proves that the concrete theorem can still inhabit the generic five-gate
receiver, while keeping that architecture outside the public root's import
boundary.

## 5. Exact Worker-1 requests

All three requests are bound to the same exact source revision and package:

```text
source  = 498dc5474d2e7bc46fdb583f29804c0bb2eab7a4
package = attack-on-primes
worker  = leaner-e-01
```

Semantic isolation:

```text
request = monster-standalone-semantics-498dc547-e01-r1
target  = +FactorExtremaMonsterSemanticsWorkCheck:leanArts
```

Standalone public root:

```text
request = monster-standalone-root-498dc547-e01-r1
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
```

Receiver compatibility:

```text
request = monster-receiver-compat-498dc547-e01-r1
target  = +FactorExtremaMonsterReceiverCompatibilityWorkCheck:leanArts
```

## 6. Evidence boundary

Static inspection found no `sorry`, `admit`, `unsafe`, or explicit `axiom`
declaration in the new direct semantic/root/compatibility sources. Static
inspection is not elaboration or a transitive axiom audit.

Promotion still requires:

1. matching request-bound native `FINISHED` evidence;
2. exit code `0` for the standalone public-root target;
3. all required declaration readouts;
4. complete acceptable `#print axioms` output;
5. no `sorryAx` or project research axiom;
6. accepted semantic and dependency audits;
7. an exact passing-revision freeze;
8. separate final certification.

A native work pass is not database admission or binary publication. Missing,
stale, or differently bound observations remain `UNKNOWN`.
