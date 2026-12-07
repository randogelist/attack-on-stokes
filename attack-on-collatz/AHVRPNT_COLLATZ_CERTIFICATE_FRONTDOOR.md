# AHVRPNT–Mazur Collatz certificate front door

Status: B-Tier conditional Lean assembly. No new axiom, `sorry`, or `admit` is introduced by this layer. Native compilation remains request-bound and must be observed separately.

## Canonical certificate kernel

The branch contains the repository's canonical certificate modules:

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

## Exact existence front door

`AHVRSupportCertificateExistence.lean` upgrades soundness to exact existence statements. It proves

```text
PrimeCoalescenceDescent
  <-> Nonempty PrimeCoalescenceCertificateGenerator
  <-> Nonempty CheckedRawPrimeCoalescenceGenerator
  <-> Nonempty Certificate.PrimeDescentGenerator
  <-> Nonempty Certificate.CheckedRawPrimeDescentGenerator.
```

The forward packaging is classical: a proposition-level existential witness is selected at every prime and placed in the generator interface. No algorithm for finding the witness is claimed. The reverse directions are constructive soundness maps.

## Finite checked tables

For each cutoff `X`, the finite table type

```text
CheckedRawPrimeCoalescenceTable X
```

contains a locally checked coalescence certificate for every prime `p <= X` with `2 < p`. The branch proves

```text
Nonempty CheckedRawPrimeCoalescenceGenerator
  <-> forall X, Nonempty (CheckedRawPrimeCoalescenceTable X)
```

and therefore

```text
PrimeCoalescenceDescent
  <-> forall X, Nonempty (CheckedRawPrimeCoalescenceTable X).
```

The reverse map takes the table at cutoff `p` to certify the prime input `p`. This is the cutoff-by-cutoff computational front door: each finite table is independently checkable, while the universal family remains the global mathematical obligation.

## Executable finite batch checker

`AHVRSupportExecutableCertificates.lean` replaces the proof-carrying cutoff table by finite raw data indexed exactly by the finite set

```text
{p : Nat | p is prime, 2 < p, p <= X}.
```

The raw type and its single Boolean checker are

```text
RawPrimeCoalescenceBatch X
RawPrimeCoalescenceBatch.check
```

and the checker satisfies the exact soundness/completeness theorem

```text
batch.check = true <-> batch.Valid.
```

At each cutoff the branch proves

```text
Nonempty (CheckedRawPrimeCoalescenceTable X)
  <-> exists batch : RawPrimeCoalescenceBatch X,
       batch.check = true.
```

It also packages accepted batches across all cutoffs as

```text
CheckedRawPrimeCoalescenceBatchFamily
```

and proves existence-equivalence with both the AHVR and canonical checked raw global streams. Thus, under the Mazur/AHVR premises,

```text
PublishedOrdinaryCollatz
  <-> Nonempty CheckedRawPrimeCoalescenceBatchFamily.
```

Only the finite checker is computational. Reconstructing an infinite global stream from independently existing batches uses classical choice and is marked noncomputable.

## Endpoint equivalence

The certificate endpoint is identified with the orbit-minimum and ordinary-map endpoints:

```text
Certificate.PositiveCollatz
  <-> OrbitMinimumCollatz
  <-> PublishedOrdinaryCollatz.
```

Under the published Mazur density interface and the AHVRPNT fixed-window variance input, the exact front doors are:

```text
PublishedOrdinaryCollatz
  <-> Nonempty Certificate.PrimeDescentGenerator

PublishedOrdinaryCollatz
  <-> Nonempty Certificate.CheckedRawPrimeDescentGenerator

PublishedOrdinaryCollatz
  <-> forall X, Nonempty (CheckedRawPrimeCoalescenceTable X)

PublishedOrdinaryCollatz
  <-> Nonempty CheckedRawPrimeCoalescenceBatchFamily.
```

The corresponding Lean endpoints are:

```text
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CERTIFICATE_DESCENT
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_NONEMPTY_CHECKED_RAW_DESCENT
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_ALL_FINITE_PRIME_TABLES
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_BATCH_FAMILY
```

Principal-sharp variants replace `FixedWindowVarianceRate` by

```text
SharpPrincipal.PrincipalSharp
+ RHToContinuousDyadicVariance.
```

## Analytic extraction of certificate existence

`AHVRSupportAnalyticCertificateBridge.lean` composes the canonical moving pair-coalescence mass route with the exact certificate front door. It proves that

```text
MazurPublishedOrdinaryDensity
+ FixedWindowVarianceRate
+ CollatzNativePairCoalescenceMassZero
```

implies each of

```text
PrimeCoalescenceDescent
Nonempty Certificate.PrimeDescentGenerator
Nonempty Certificate.CheckedRawPrimeDescentGenerator
forall X, Nonempty (CheckedRawPrimeCoalescenceTable X)
Nonempty CheckedRawPrimeCoalescenceBatchFamily.
```

The principal-sharp versions consume `PrincipalSharp` and `RHToContinuousDyadicVariance` in place of the fixed-window premise. This bridge is logical and classical: it proves existence of checked certificates from the analytic closure, but does not extract a practical search algorithm or a numerical complexity bound.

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

## Evidence boundary

A compile pass for this package would verify only the conditional Lean composition at its exact source revision. It would not construct a global prime-descent stream, prove the Mazur provider, prove the variance provider, or establish unconditional Collatz. The finite-table and finite-batch equivalences are logical certification interfaces, not claims that the infinitely many tables or batches have been generated.
