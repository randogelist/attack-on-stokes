# AHVRPNT–Mazur Collatz prime-defect majorant

Status: B-Tier conditional Lean assembly. No new axiom, `sorry`, or `admit` is introduced. Native compilation is request-bound and has not been established for this revision.

## Finite-state kernel

`AttackOnCollatz/PrimeDefectMajorant.lean` defines a finite state system

```text
Certificate.PrimeDefectMajorant k
```

with:

- a state assignment for prime inputs;
- a natural rank on the finite state space;
- predecessor states;
- an unresolved-defect predicate;
- strict rank decrease along predecessor edges;
- propagation of every unresolved defect to a predecessor;
- capture of every prime lacking a strict smaller-prime coalescence certificate.

Strict rank descent proves that no defect state exists. The `captures` field then yields a proof-carrying `Certificate.PrimeDescentGenerator`.

## AHVR bridge

`AttackOnCollatz/AHVRSupportPrimeDefectMajorant.lean` proves

```text
Certificate.PrimeDefectMajorant k
  -> PrimeCoalescenceDescent
  -> Nonempty Certificate.PrimeDescentGenerator
  -> Nonempty Certificate.CheckedRawPrimeDescentGenerator
  -> Nonempty CheckedRawPrimeCoalescenceBatchFamily
  -> CofinalCheckedPrimeCoalescenceBatches.
```

Consequently,

```text
MazurPublishedOrdinaryDensity
+ FixedWindowVarianceRate
+ Certificate.PrimeDefectMajorant k
-> PublishedOrdinaryCollatz.
```

The principal-sharp route replaces `FixedWindowVarianceRate` with

```text
SharpPrincipal.PrincipalSharp
+ RHToContinuousDyadicVariance.
```

## Exact existence equivalence

The module constructs a one-state majorant from proposition-level strict prime coalescence. The finite graph is vacuous; all global content is concentrated in its `captures` field. It therefore proves the exact logical equivalences

```text
PrimeCoalescenceDescent
  <-> Nonempty (Certificate.PrimeDefectMajorant 1)

PrimeCoalescenceDescent
  <-> exists k, Nonempty (Certificate.PrimeDefectMajorant k).
```

Under the published Mazur and AHVR variance inputs this becomes

```text
PublishedOrdinaryCollatz
  <-> Nonempty (Certificate.PrimeDefectMajorant 1)

PublishedOrdinaryCollatz
  <-> exists k, Nonempty (Certificate.PrimeDefectMajorant k).
```

These existence equivalences do **not** make the one-state construction an effective finite proof: its `captures` field is already the global prime-descent statement. A genuinely useful finite majorant must discharge `captures`, `propagates`, and `decreases` from independent finite data plus a coverage theorem.

## Evidence boundary

A native work pass would verify only the conditional Lean composition at its exact source revision. It would not construct an effective finite majorant, establish the Mazur provider, establish the fixed-window variance provider, or prove Collatz unconditionally.
