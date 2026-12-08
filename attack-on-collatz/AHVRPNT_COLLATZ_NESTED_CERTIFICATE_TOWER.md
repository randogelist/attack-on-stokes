# AHVRPNT–Mazur Collatz nested certificate tower

Status: B-Tier conditional Lean assembly. The module introduces no new axiom, `sorry`, or `admit`. Native compilation is request-bound and remains unverified for this revision.

## Uniform checked generator

A proof-indexed checked stream may return syntactically different raw data when supplied different proofs of the same primality facts. The module

```text
AttackOnCollatz/AHVRSupportNestedExecutableCertificates.lean
```

normalizes this interface to

```text
UniformCheckedRawPrimeCoalescenceGenerator
```

with one function

```text
Nat -> RawPrimeCoalescenceCert
```

and a checker theorem for every prime above two.

It proves existence-equivalence with the earlier checked stream interface.

## Restriction-compatible tower

For a uniform generator, the batch at cutoff `X` is its literal restriction to

```text
{p : Nat | p is prime, 2 < p, p <= X}.
```

The resulting type

```text
NestedCheckedRawPrimeCoalescenceBatches
```

contains:

- an accepted raw batch at every cutoff;
- one Boolean checker equation for each batch;
- exact compatibility under every restriction `X <= Y`:

```text
(batch Y).restrict hXY = batch X.
```

The branch proves

```text
Nonempty CheckedRawPrimeCoalescenceGenerator
  <-> Nonempty NestedCheckedRawPrimeCoalescenceBatches

Nonempty Certificate.CheckedRawPrimeDescentGenerator
  <-> Nonempty NestedCheckedRawPrimeCoalescenceBatches.
```

Thus the tower is not merely a collection of unrelated accepted finite batches. Every larger batch extends all smaller batches exactly.

## Collatz front door

Under the published Mazur density and AHVR fixed-window variance inputs:

```text
PublishedOrdinaryCollatz
  <-> Nonempty NestedCheckedRawPrimeCoalescenceBatches.
```

The corresponding endpoint is

```text
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NESTED_CHECKED_BATCHES.
```

Principal-sharp, finite-state-majorant, and canonical pair-coalescence-mass routes also produce the same nested tower.

## Evidence boundary

The reverse construction from an inhabited tower to a global stream is finite at each prime input, but existence of the entire tower remains the global mathematical obligation. The analytic extraction uses logical/classical existence and does not provide a practical certificate-search runtime. A native work pass would verify only this conditional source composition at its exact revision.
