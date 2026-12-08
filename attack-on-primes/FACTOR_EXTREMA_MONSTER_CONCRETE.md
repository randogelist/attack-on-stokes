# FACTOR-EXTREMA MONSTER — CONCRETE FIVE-GATE ROOT

Branch: `main`  
Target: `FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE`  
Classification: `CONCRETE_FIVE_GATE_CLOSURE_SUBMITTED_UNVERIFIED`

## 1. Exact source binding

The native candidate is frozen at:

```text
5a90bd7fbed82643c77cfb60a6b04a73e1a41205
```

Files:

```text
attack-on-primes/FactorExtremaMonsterConcrete.lean
attack-on-primes/FactorExtremaMonsterConcreteWorkCheck.lean
```

Lake target:

```text
+FactorExtremaMonsterConcreteWorkCheck:leanArts
```

## 2. Concrete gate contract

The original `FactorExtrema.Monster.MONSTER_THEOREM` remains the generic
five-gate receiver.  This module supplies one exact, non-dummy specification
and proves every gate from existing factor-extrema theorems.

### Gate 1 — least-prime peel

For every `1 < n`:

```text
minFac(n) is prime,
minFac(n) * maxProperFactor(n) = n,
maxProperFactor(n) < n,
factorization(maxProperFactor(n))
  = factorization(n) - single(minFac(n),1),
Ω(maxProperFactor(n)) = Ω(n)-1.
```

### Gate 2 — greatest-prime peel

For every `1 < n`:

```text
maxPrimeFactor(n) is prime,
maxPrimeFactor(n) * leastPrimeCoatom(n) = n,
leastPrimeCoatom(n) < n,
factorization(leastPrimeCoatom(n))
  = factorization(n) - single(maxPrimeFactor(n),1),
Ω(leastPrimeCoatom(n)) = Ω(n)-1.
```

### Gate 3 — multiplicative bounded descent

The discrete interpretation is fixed explicitly:

```text
TropicalPrimeSupportLaws
TropicalCoatomLaws
CanonicalStrippingPackage(n) for every 1 < n
```

The canonical ascending and descending stripping paths are monotone, multiply
back to `n`, and have exactly `Ω(n)` entries.  No continuous bounded-variation
claim is inferred.

### Gate 4 — arithmetic-geometric spectral bridge

For every positive `n`:

```text
MellinExtremaDuality(n)
GibbsComplementDuality(n)
MomentEntropyDuality(n)
```

This includes exact Mellin reflection, the min/max-proper kernel gauge,
normalized Gibbs transport, reflected expectation, centered-moment parity,
variance evenness, and entropy evenness.

### Gate 5 — explicit collapse

For every `1 < n`:

```text
minFac(n) = maxPrimeFactor(n) ↔ IsPrimePow(n),
primeSupportWidth(n) = 0 ↔ IsPrimePow(n),
¬Prime(n) →
  (minFac(n) * maxPrimeFactor(n) = n ↔ Ω(n)=2).
```

## 3. Root declarations

```lean
FactorExtrema.Monster.concreteSpecification
FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE_RECEIVER
FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE
```

The final theorem returns the flattened package:

```text
StructuralFactorPackage(n)
∧ LeastPrimePeelStatement(n)
∧ GreatestPrimePeelStatement(n)
∧ MultiplicativeBVDescentStatement(n)
∧ ArithmeticGeometrySpectralStatement(n)
∧ ExplicitCollapseStatement(n).
```

No theorem-equivalent hypothesis, free assembly map, selected integer, dummy
instance, or computational-compression assumption is used.

## 4. Worker-1 submission

```text
request = monster-concrete-5a90bd7f-e01-r1
worker  = leaner-e-01
source  = 5a90bd7fbed82643c77cfb60a6b04a73e1a41205
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
```

Scheduler publication:

```text
30183637d4bfb1812e0d790058ed5e5d5f7c17b8
```

## 5. Evidence boundary

The source has been statically inspected and contains no `sorry`, `admit`,
`unsafe`, or explicit `axiom` declaration.  Static inspection does not prove
elaboration or transitive axiom freedom.

Promotion requires:

1. exact request-bound native `FINISHED` evidence;
2. exit code `0`;
3. all expected declaration readouts;
4. complete and acceptable `#print axioms` output;
5. no `sorryAx` or project research axiom;
6. accepted dependency audit;
7. exact passing-revision freeze;
8. separate final certification.

A native work pass is not database admission or binary publication.  Missing,
stale, or differently bound observations remain `UNKNOWN`.
