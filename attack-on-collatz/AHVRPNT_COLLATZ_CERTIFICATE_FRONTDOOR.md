# AHVRPNT–Mazur Collatz certificate front door

Status: B-Tier conditional Lean assembly. No new axiom, `sorry`, or `admit` is introduced by this layer. Native compilation remains request-bound and must be observed separately.

## Canonical certificate kernel

The branch now contains the repository's canonical certificate modules:

```text
AttackOnCollatz/CertificateCore.lean
AttackOnCollatz/CertificateCheckers.lean
AttackOnCollatz/CertificateSpine.lean
```

The canonical strict-prime certificate for a prime `p` consists of

```text
q          : Nat
prime_q    : Nat.Prime q
smaller    : q < p
pSteps     : Nat
qSteps     : Nat
meet       : iterate pSteps p = iterate qSteps q
```

This is exactly the same mathematical datum as the AHVR prime-coalescence witness.

## Lossless bridge

`AHVRSupportCertificateBridge.lean` proves conversions in both directions:

```text
PrimeCoalescenceWitness p
  <-> Certificate.PrimeDescentCert p

PrimeCoalescenceCertificateGenerator
  <-> Certificate.PrimeDescentGenerator

RawPrimeCoalescenceCert
  <-> Certificate.RawPrimeDescentCert
```

The raw validity predicates and Boolean checker results are definitionally identical after conversion. The two checked global stream formats are converted in both directions.

## Endpoint equivalence

The certificate endpoint is identified with the orbit-minimum and ordinary-map endpoints:

```text
Certificate.PositiveCollatz
  <-> OrbitMinimumCollatz
  <-> PublishedOrdinaryCollatz.
```

Hence the existing complete A-tier system gives ordinary Collatz:

```text
PUBLISHED_ORDINARY_COLLATZ_OF_A_TIER_CERTIFICATE_SYSTEM
PUBLISHED_ORDINARY_COLLATZ_OF_A_TIER_RAW_CERTIFICATE_SYSTEM
```

These are soundness wrappers. They do not construct the required global generators.

## Two closure modes

### Constructive A-tier kernel

```text
Certificate.BasinPrimeGenerator
+ Certificate.PrimeDescentGenerator
-> Certificate.PositiveCollatz
-> PublishedOrdinaryCollatz.
```

### Mazur/AHVR prime-only kernel

```text
MazurPublishedOrdinaryDensity
+ FixedWindowVarianceRate
+ Certificate.PrimeDescentGenerator
-> PublishedOrdinaryCollatz.
```

On the second route, the basin generator is replaced by Mazur's density amplification and the prime/integer total-variation bridge. Therefore the descent component of an A-tier certificate system is sufficient:

```text
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_A_TIER_DESCENT_COMPONENT
```

The principal-sharp variant replaces `FixedWindowVarianceRate` with

```text
SharpPrincipal.PrincipalSharp
+ RHToContinuousDyadicVariance.
```

## Evidence boundary

A compile pass for this package would verify only the conditional Lean composition at its exact source revision. It would not construct a global prime-descent stream, prove the Mazur provider, prove the variance provider, or establish unconditional Collatz.
