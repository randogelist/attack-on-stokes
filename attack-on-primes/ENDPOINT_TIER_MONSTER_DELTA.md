# ENDPOINT TIER DELTA — FACTOR-EXTREMA MONSTER

This delta supersedes stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated as a
whole.

## Current preferred candidate

```text
[AN-MONSTER-001] FactorExtrema.Monster.MONSTER_THEOREM
  Evidence: PREPARED_UNVERIFIED at
  eef10a424e2656d351f9c9b9c12aa38f58808783.
  Classification: A-TIER - NOT SURE IF.
```

The public theorem is the direct, receiver-free source theorem:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
  {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n
```

The preferred native request is the smallest work-check that contains the
actual public theorem and all five direct gate proofs:

```text
request = monster-direct-propdata-eef10a42-e01-r1
source  = eef10a424e2656d351f9c9b9c12aa38f58808783
package = attack-on-primes
target  = +FactorExtremaMonsterDirectRootWorkCheck:leanArts
worker  = leaner-e-01
```

Its exact project dependency chain is:

```text
FactorExtremaMonsterDirectRootWorkCheck
  -> FactorExtremaMonsterConcrete
      -> FactorExtremaMonsterWellFounded
          -> FactorExtremaMonsterSemantics
              -> FactorExtremaStructural
```

This path excludes the generic gate receiver and also excludes the later
canonical, exact-canonical, and terminal wrapper modules. Those modules may be
verified independently, but they are not required to certify the public
`MONSTER_THEOREM` declaration.

## Supplementary stronger package

The zero-input terminal strengthening remains:

```lean
FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT :
  FactorExtrema.Monster.MonsterTerminalPackage
```

The broader repaired work-check is:

```text
request = monster-a-tier-propdata-eef10a42-e01-r1
source  = eef10a424e2656d351f9c9b9c12aa38f58808783
package = attack-on-primes
target  = +FactorExtremaMonsterATierWorkCheck:leanArts
worker  = leaner-e-01
```

It checks canonical and terminal wrappers in addition to the public theorem.
A failure in those optional wrappers does not by itself refute or invalidate a
successful exact direct-root work check.

## Concrete mathematical package

For every `n > 1`, the public package proves:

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

The public theorem is assembled directly from:

```text
STRUCTURAL_FACTOR_EXTREMA
LEAST_PRIME_PEEL_GATE_PROOF
GREATEST_PRIME_PEEL_GATE_PROOF
MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
EXPLICIT_COLLAPSE_GATE_PROOF
```

No arbitrary `MonsterSpecification`, gate-class premise, selected integer,
free assembly implication, dummy gate, or theorem-equivalent assumption occurs
in this proof route.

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

## Source-invariance observation

Static GitHub readback established that the following direct-chain files at the
pinned request revision remained unchanged through repository revision
`25719454a67d6b2a87942b4fb079c388e2f84086`:

```text
FactorExtremaMonsterSemantics.lean
FactorExtremaMonsterWellFounded.lean
FactorExtremaMonsterConcrete.lean
FactorExtremaMonsterDirectRootWorkCheck.lean
```

This observation does not replace native elaboration. It only establishes that
later unrelated repository work did not alter the submitted direct theorem
source.

## Non-promotion boundary

The preferred candidate remains unpromoted without all of:

```text
matching request-bound native FINISHED receipt
exit code 0
complete expected declaration readout
complete reviewed axiom readout
no sorryAx
no project research axiom
exact passing-revision freeze
separate final-certification authority
```

This delta changes source classification and certification routing only. It
does not claim:

```text
native work pass
final certification
database admission
published binary
A-Tier promotion
```
