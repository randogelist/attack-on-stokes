# ENDPOINT TIER DELTA — FACTOR-EXTREMA MONSTER

This delta supersedes stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated as a
whole.

## Current preferred candidate

```text
[AN-MONSTER-001] FactorExtrema.Monster.MONSTER_THEOREM
  Evidence: PREPARED_UNVERIFIED at
  5e76ead1b4e692ac7585edc74f349d76ac307ef4.
  Classification: A-TIER - NOT SURE IF.
```

The public theorem is the direct, receiver-free declaration:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
  {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n
```

## Preferred minimal native request

The preferred work-check now contains exactly:

```lean
example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

#check @FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
```

It is a module facet of the already registered
`FactorExtremaMonsterConcrete` library, so no additional `lean_lib` target is
needed.

```text
request = monster-public-root-minimal-5e76ead1-e01-r1
source  = 5e76ead1b4e692ac7585edc74f349d76ac307ef4
package = attack-on-primes
target  = +FactorExtremaMonsterConcrete.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

The exact project dependency chain is:

```text
FactorExtremaMonsterConcrete.PublicRootWorkCheck
  -> FactorExtremaMonsterConcrete
      -> FactorExtremaMonsterWellFounded
          -> FactorExtremaMonsterSemantics
              -> FactorExtremaStructural
```

This path excludes the generic gate receiver, receiver compatibility,
canonical wrappers, exact-canonical wrappers, and the terminal package.

The root-level `#print axioms` readout is transitive over the complete theorem
proof term. Component-level work checks remain useful diagnostics but are not
additional prerequisites for a native pass of this exact public theorem.

## Diagnostic and supplementary requests

The retained diagnostic chain is:

```text
monster-semantics-propdata-eef10a42-e01-r1
  +FactorExtremaMonsterSemanticsWorkCheck:leanArts

monster-well-founded-propdata-eef10a42-e01-r1
  +FactorExtremaMonsterWellFoundedWorkCheck:leanArts

monster-direct-propdata-eef10a42-e01-r1
  +FactorExtremaMonsterDirectRootWorkCheck:leanArts
```

The supplementary zero-input and terminal checks are:

```text
monster-direct-universal-eef10a42-e01-r1
  +FactorExtremaMonsterUniversalWorkCheck:leanArts

monster-a-tier-propdata-eef10a42-e01-r1
  +FactorExtremaMonsterATierWorkCheck:leanArts
```

None can replace the exact preferred minimal request, and none is required if
the preferred request itself passes with the accepted declaration and axiom
readouts.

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

## Exact source identities

At the preferred source revision:

```text
FactorExtremaMonsterConcrete/PublicRootWorkCheck.lean
  be066d4961f15f19fbaea9eabda8a19393196bde

FactorExtremaMonsterConcrete.lean
  0a8ee99bd147d6b85813a22da489d60a39fe3bf6

FactorExtremaMonsterWellFounded.lean
  0f884630a8c3cbc024ad90b3ee4c5406c5f9e075

FactorExtremaMonsterSemantics.lean
  f24852095b0a646c07e3478bb1393893550de991

FactorExtremaStructural.lean
  d261dce905a73d7dff68778da6457ef1ede3897f
```

These identities are static source evidence only, not elaboration evidence.

## Non-promotion boundary

The preferred candidate remains unpromoted without all of:

```text
matching request-bound native FINISHED receipt
exit code 0
public MONSTER_THEOREM declaration readout
complete reviewed transitive axiom readout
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
