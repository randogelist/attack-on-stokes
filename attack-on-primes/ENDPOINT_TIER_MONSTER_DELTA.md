# ENDPOINT TIER DELTA — FACTOR-EXTREMA MONSTER

This delta supersedes stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated as a
whole.

## Current preferred candidate

```text
[AN-MONSTER-001] FactorExtrema.Monster.MONSTER_THEOREM
[AN-MONSTER-002] FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT
  Evidence: PREPARED_UNVERIFIED at
  eef10a424e2656d351f9c9b9c12aa38f58808783.
  Classification: A-TIER - NOT SURE IF.
```

The public theorem is the direct, receiver-free source theorem:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
  {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n
```

The zero-input terminal root is:

```lean
FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT :
  FactorExtrema.Monster.MonsterTerminalPackage
```

The exact decisive Worker-1 request is:

```text
request = monster-a-tier-propdata-eef10a42-e01-r1
source  = eef10a424e2656d351f9c9b9c12aa38f58808783
package = attack-on-primes
target  = +FactorExtremaMonsterATierWorkCheck:leanArts
worker  = leaner-e-01
```

## Receiver-free theorem chain

```text
FactorExtremaMonsterATierWorkCheck
  -> FactorExtremaMonsterTerminal
      -> FactorExtremaMonsterCanonicalExact
          -> FactorExtremaMonsterCanonical
              -> FactorExtremaMonsterUniversal
                  -> FactorExtremaMonsterConcrete
                      -> FactorExtremaMonsterWellFounded
                          -> FactorExtremaMonsterSemantics
                              -> FactorExtremaStructural
```

The generic five-gate receiver remains isolated in
`FactorExtremaMonsterSpine` and the separate compatibility module. It is not in
the public theorem's dependency path.

## Concrete mathematical package

For every `n > 1`, the package proves:

```text
StructuralFactorPackage n
LeastPrimePeelStatement n
GreatestPrimePeelStatement n
MultiplicativeBVDescentStatement n
ArithmeticGeometrySpectralStatement n
ExplicitCollapseStatement n
```

Each canonical multiplicative path:

```text
starts at n
ends at 1
has Omega n transitions
has variation Omega n
uses prime transition factors
satisfies factor * next = current
satisfies 0 < next < current
satisfies Omega(next) = Omega(current) - 1
```

## Canonical and exact-canonical normal forms

The path-bearing records live in `Type`:

```lean
CanonicalMonsterNormalFormData n
ExactCanonicalMonsterNormalFormData n
```

The public theorem surfaces remain propositions:

```lean
CanonicalMonsterNormalForm n :=
  Nonempty (CanonicalMonsterNormalFormData n)

ExactCanonicalMonsterNormalForm n :=
  Nonempty (ExactCanonicalMonsterNormalFormData n)
```

This separation repairs the prior invalid attempt to project `Type`-valued
path fields from a `Prop` structure. It adds no mathematical premise.

The canonical layer proves uniqueness of the ascending and descending prime
factor lists and residual chains. The exact layer upgrades those data equalities
to equality of complete `PeelPath` and `WellFoundedPeelPath` objects.

Principal roots:

```text
MONSTER_THEOREM_CANONICAL_NORMAL_FORM
MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT
MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
MONSTER_THEOREM_TERMINAL_ROOT
MONSTER_THEOREM_TERMINAL_POINTWISE
```

## Source closure of BA-038 through BA-042

The five former B-Tier obligations have concrete source constructions:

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

## Non-promotion boundary

The obsolete boundary

```text
MONSTER_THEOREM without inhabitants of all five gate classes
```

is replaced by:

```text
The repaired pointwise and terminal Monster roots without a matching
request-bound native FINISHED exit-0 receipt, complete accepted declaration and
axiom readouts, an exact passing-revision freeze, and separate final
certification.
```

This delta changes source classification only. It does not claim:

```text
native work pass
final certification
database admission
published binary
A-Tier promotion
```
