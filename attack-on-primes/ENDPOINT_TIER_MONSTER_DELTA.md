# ENDPOINT TIER DELTA — FACTOR-EXTREMA MONSTER

This delta supersedes the stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated as a
whole.

## Replacement for AS-038

```text
[AN-MONSTER-001] FactorExtrema.Monster.MONSTER_THEOREM
  Evidence: PREPARED_UNVERIFIED at
  0a49f9012cc3f597af30bd43f8958bd7fa5785c8.
  Classification: A-TIER - NOT SURE IF.
```

The public theorem is no longer the five-instance receiver. It is the direct
unconditional source theorem

```lean
FactorExtrema.Monster.MONSTER_THEOREM
  {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n
```

and is definitionally routed through `MONSTER_THEOREM_DIRECT`. The generic
receiver has the distinct name `MONSTER_THEOREM_FROM_GATES`.

The source proves:

```text
StructuralFactorPackage n
LeastPrimePeelStatement n
GreatestPrimePeelStatement n
MultiplicativeBVDescentStatement n
ArithmeticGeometrySpectralStatement n
ExplicitCollapseStatement n
```

Its exact Worker-1 request is:

```text
monster-direct-terminal-0a49f901-e01-r1
```

Native elaboration, axiom readout, and final certification remain unobserved;
therefore this delta does not place the theorem in A-Tier unconditional.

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

The bounded-descent construction now includes explicit ordered residual paths,
terminal residual `1`, prime-labelled exact transitions
`factor * next = current`, and step count/variation exactly `Ω n` in both
directions.

## Replacement for the old non-promotion sentence

The obsolete sentence

```text
MONSTER_THEOREM without inhabitants of all five gate classes
```

is replaced by:

```text
FactorExtrema.Monster.MONSTER_THEOREM without a matching request-bound native
FINISHED exit-0 receipt, complete accepted axiom readout, exact passing-
revision freeze, and separate final certification.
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
