# AHVRPNT–Collatz checked prime-defect graph

Status: B-Tier conditional Lean assembly. The module introduces no axiom,
`sorry`, or `admit`. Native compilation is request-bound and has not been
established for this revision.

## Ported constructive certificate layer

The branch now contains:

```text
AttackOnCollatz/AHVRBasinPrime.lean
AttackOnCollatz/CertificateClosure.lean
AttackOnCollatz/CertificateClosureCheckers.lean
AttackOnCollatz/AHVRSupportCheckedPrimeDefectMajorant.lean
```

The basin-window port corrects the projection name to the declared field
`BasinPrimeWindowCert.supported`.

## Executable finite graph

The raw ranked graph is

```text
Certificate.RawPrimeDefectGraph k
```

with data

```text
rank         : Fin k -> Nat
predecessors : Fin k -> Finset (Fin k).
```

Its Boolean checker exhaustively verifies

```text
forall i j,
  j in predecessors i -> rank j < rank i.
```

The soundness theorem is

```text
Certificate.RawPrimeDefectGraph.check_sound.
```

This executable check proves only strict rank decrease. It does not conceal the
global arithmetic and dynamical obligations.

## Explicit coverage theorem

The separate structure

```text
Certificate.PrimeDefectCoverage graph
```

contains:

```text
state      : Nat -> Fin k
defect     : Fin k -> Prop
propagates : every defect state has a predecessor defect
captures   : every unsupported prime is mapped to a defect state.
```

The combined proof-carrying input is

```text
Certificate.CheckedRawPrimeDefectMajorant k
```

consisting of raw graph data, one successful Boolean checker equation, and the
coverage theorem. It lifts to the earlier `PrimeDefectMajorant k`, whose
well-founded rank argument eliminates all unsupported primes.

## Closure chain

The checked graph supplies:

```text
PrimeCoalescenceDescent
Nonempty Certificate.PrimeDescentGenerator
Nonempty Certificate.CheckedRawPrimeDescentGenerator
Nonempty NestedCheckedRawPrimeCoalescenceBatches.
```

Under the published Mazur density and AHVR fixed-window variance inputs:

```text
Certificate.CheckedRawPrimeDefectMajorant k
  -> PublishedOrdinaryCollatz.
```

The complete constructive route remains:

```text
Certificate.CheckedRawBasinPrimeGenerator
+ Certificate.CheckedRawPrimeDefectMajorant k
-> Certificate.PositiveCollatz
-> PublishedOrdinaryCollatz.
```

The Mazur/AHVR route needs only the checked prime-defect majorant; it replaces
the basin generator by density amplification and prime/integer total variation.

## Exact existence normalization

The branch also proves

```text
PrimeCoalescenceDescent
  <-> Nonempty (Certificate.CheckedRawPrimeDefectMajorant 1)
```

and

```text
PrimeCoalescenceDescent
  <-> exists k,
       Nonempty (Certificate.CheckedRawPrimeDefectMajorant k).
```

The reverse one-state construction is deliberately non-effective. Its graph is
trivial and passes the rank checker, but its `captures` proof already consumes
the global prime-coalescence statement. Therefore this equivalence normalizes
logical existence; it is not a finite proof of Collatz.

A genuinely constructive finite-state attack must independently establish the
coverage fields, especially `captures`, from finite or uniform arithmetic data.

## Public endpoints

```text
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CHECKED_RAW_PRIME_DEFECT_MAJORANT

AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_RAW_PRIME_DEFECT_MAJORANT_ONE

AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_EXISTS_CHECKED_RAW_PRIME_DEFECT_MAJORANT

AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_RAW_PRIME_DEFECT_MAJORANT_ONE

PUBLISHED_ORDINARY_COLLATZ_OF_CHECKED_RAW_CONSTRUCTIVE_CLOSURE
```

## Evidence boundary

A native work pass would verify the conditional Lean composition and the finite
rank-checker soundness at one exact source revision. It would not prove the
coverage theorem, manufacture a defect graph, prove the Mazur or variance
providers, or establish unconditional Collatz.
