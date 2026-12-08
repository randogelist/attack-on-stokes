# ENDPOINT TIER DELTA — FACTOR-EXTREMA MONSTER

This delta supersedes the stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated as a
whole.

## Replacement for AS-038

```text
[AN-MONSTER-001] FactorExtrema.Monster.MONSTER_THEOREM
  Evidence: PREPARED_UNVERIFIED at
  6a13f36af3d0f5a18ec4ecf802cf45c807999c07.
  Classification: A-TIER - NOT SURE IF.
```

The public theorem is no longer the five-instance receiver. It is the direct,
receiver-free source theorem

```lean
FactorExtrema.Monster.MONSTER_THEOREM
  {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n
```

and is routed through `MONSTER_THEOREM_DIRECT`. Its project import chain is:

```text
FactorExtremaMonsterConcrete
  -> FactorExtremaMonsterWellFounded
      -> FactorExtremaMonsterSemantics
          -> FactorExtremaStructural
```

The generic receiver has the distinct name `MONSTER_THEOREM_FROM_GATES` and
is isolated in the separate compatibility direction.

The concrete package proves:

```text
StructuralFactorPackage n
LeastPrimePeelStatement n
GreatestPrimePeelStatement n
MultiplicativeBVDescentStatement n
ArithmeticGeometrySpectralStatement n
ExplicitCollapseStatement n
```

The multiplicative-descent component now contains two strict well-founded
paths. Every transition proves:

```text
factor is prime
0 < next
factor * next = current
next < current
Omega(next) = Omega(current) - 1
```

Each path starts at `n`, terminates at `1`, has exactly `Omega n` transitions,
and has discrete variation exactly `Omega n`.

The exact pointwise-root Worker-1 request is:

```text
monster-well-founded-6a13f36a-e01-r1
```

Native elaboration, axiom readout, and final certification remain unobserved;
therefore this delta does not place the theorem in A-Tier unconditional.

## Universal capstone

```text
[AN-MONSTER-002] FactorExtrema.Monster.MONSTER_THEOREM_UNIVERSAL_ROOT
  Evidence: PREPARED_UNVERIFIED at
  3efc19f4e6aab361fa1957e07c3f0bbcc74f76e2.
  Classification: A-TIER - NOT SURE IF.
```

The universal named-certificate root is the zero-input proposition:

```lean
FactorExtrema.Monster.MONSTER_THEOREM_UNIVERSAL_ROOT :
  UniversalConcreteMonsterCertificateTheory
```

where

```lean
UniversalConcreteMonsterCertificateTheory :=
  ∀ n : ℕ, 1 < n → ConcreteMonsterCertificate n
```

The conjunction and named-field formulations are proved equivalent by:

```lean
CONCRETE_MONSTER_PACKAGE_IFF_CERTIFICATE
UNIVERSAL_MONSTER_THEORY_IFF_CERTIFICATE
```

The exact universal-root Worker-1 request is:

```text
monster-universal-3efc19f4-e01-r1
```

with target:

```text
+FactorExtremaMonsterUniversalWorkCheck:leanArts
```

## Source closure of BA-038 through BA-042

The five former B-Tier obligations now have concrete source constructions:

```text
BA-038  LEAST_PRIME_PEEL_GATE_PROOF
BA-039  GREATEST_PRIME_PEEL_GATE_PROOF
BA-040  MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
BA-041  ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
BA-042  EXPLICIT_COLLAPSE_GATE_PROOF
```

Their source classification is:

```text
PREPARED_UNVERIFIED — no longer open paper obligations,
but not native-verified or finally certified.
```

## Replacement for the old non-promotion sentence

The obsolete sentence

```text
MONSTER_THEOREM without inhabitants of all five gate classes
```

is replaced by:

```text
FactorExtrema.Monster.MONSTER_THEOREM and
FactorExtrema.Monster.MONSTER_THEOREM_UNIVERSAL_ROOT without matching
request-bound native FINISHED exit-0 receipts, complete accepted axiom
readouts, exact passing-revision freezes, and separate final certification.
```

## Evidence boundary

This delta changes source classification only. It does not claim:

```text
native work pass
final certification
database admission
published binary
A-Tier promotion
```
