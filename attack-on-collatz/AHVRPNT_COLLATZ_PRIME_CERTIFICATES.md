# Checked prime-coalescence certificates

`AttackOnCollatz/AHVRSupportPrimeCertificate.lean` turns the constructive
prime-support condition into a proof-carrying interface.

## Raw payload

For a prime input `p`, an untrusted producer emits

```text
(q, leftSteps, rightSteps).
```

The executable checker verifies

```text
Nat.Prime q
q < p
iterate leftSteps p = iterate rightSteps q.
```

The Lean objects are

```text
RawPrimeCoalescenceCert
validPrimeCoalescenceCert
checkPrimeCoalescenceCert
CheckedRawPrimeCoalescenceCert
```

and the exact checker theorem is

```text
checkPrimeCoalescenceCert p cert = true
  <-> validPrimeCoalescenceCert p cert.
```

## Global generator

```text
CheckedRawPrimeCoalescenceGenerator
```

returns one locally checked payload for every prime `p > 2`. The soundness
chain is

```text
CheckedRawPrimeCoalescenceGenerator
-> PrimeCoalescenceCertificateGenerator
-> PrimeCoalescenceDescent
-> PrimeSupportCollatz.
```

Strict descent in the prime label makes the global argument well founded.
Neither the raw producer nor its search procedure is trusted by the proof
kernel; only primality, strict order, and the finite iterate equality are
consumed.

## Collatz endpoints

Under the published Mazur density interface and the existing AHVRPNT
fixed-window transfer:

```text
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_GENERATOR
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CHECKED_RAW_PRIME_COALESCENCE
```

conclude ordinary positive-integer Collatz. Principal-sharp variants are also
exposed.

These are conditional soundness theorems. They do not construct the infinite
generator, certify a finite database as complete, or establish Collatz without
the displayed providers.
