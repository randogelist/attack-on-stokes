# AHVRPNT–Mazur constructive prime-support front door

Status: B-Tier conditional Lean assembly. No new axiom, `sorry`, or `admit` is introduced.

## Prime-only statements

`AttackOnCollatz/AHVRSupportPrimeDescent.lean` defines four formulations.

```text
PrimeSupportCollatz
```

Every prime `p` has actual infinite orbit minimum `1`.

```text
PrimeMinimumDescent
```

Every prime `p > 2` has a smaller prime `q < p` with

```text
orbitMinimum p = orbitMinimum q.
```

```text
PrimeCheckpointDescent
```

Every prime `p > 2` actually encounters a smaller prime `q < p` on its forward
shortcut orbit.

```text
PrimeCoalescenceDescent
```

Every prime `p > 2` coalesces with a smaller prime `q < p`: there are times
`r,s` with

```text
iterate r p = iterate s q.
```

The coalescence version is the weakest constructive interface. It does not
require a direct hit or equality at the same time.

## Unconditional prime-level equivalences

Strong induction on the prime label proves

```text
PrimeSupportCollatz
  <-> PrimeMinimumDescent
  <-> PrimeCheckpointDescent
  <-> PrimeCoalescenceDescent.
```

The base point is the prime `2`, whose shortcut orbit reaches `1`. For the
coalescence direction, a smaller prime reaches `1` by induction; every later
tail of that orbit still reaches `1`; hence the coalescing larger prime reaches
`1` as well.

The named theorems are:

```text
primeSupportCollatz_iff_minimumDescent
primeSupportCollatz_iff_checkpointDescent
primeSupportCollatz_iff_coalescenceDescent
primeMinimumDescent_iff_checkpointDescent
primeMinimumDescent_iff_coalescenceDescent
primeCheckpointDescent_iff_coalescenceDescent
```

## AHVRPNT–Mazur promotion to full Collatz

Prime support makes the bad-prime mass identically zero at every cutoff. The
existing total-variation theorem transfers a hypothetical Mazur positive
bad-integer density gap to prime starts, producing a contradiction.

Consequently, under

```text
MazurPublishedOrdinaryDensity
FixedWindowVarianceRate
```

the module proves the exact equivalences

```text
PublishedOrdinaryCollatz <-> PrimeSupportCollatz
PublishedOrdinaryCollatz <-> PrimeMinimumDescent
PublishedOrdinaryCollatz <-> PrimeCheckpointDescent
PublishedOrdinaryCollatz <-> PrimeCoalescenceDescent.
```

The public endpoints are:

```text
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_MINIMUM_DESCENT
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_CHECKPOINT_DESCENT
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
```

and the corresponding one-way closure theorems.

Principal-sharp variants replace `FixedWindowVarianceRate` by

```text
SharpPrincipal.PrincipalSharp
RHToContinuousDyadicVariance.
```

## Remaining constructive obligation

This route isolates a discrete support target independent of density language:
construct, for every prime `p > 2`, a certificate that its orbit coalesces with
some smaller prime. The existing certificate branch uses exactly this
well-founded prime-label mechanism. A compiler pass for this module would only
verify the conditional equivalences; it would not construct the global descent
certificates or establish Collatz unconditionally.
