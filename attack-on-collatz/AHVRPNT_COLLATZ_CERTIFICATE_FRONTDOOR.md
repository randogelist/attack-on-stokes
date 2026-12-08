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

The reverse map takes the table at cutoff `p` to certify the prime input `p`.

## Executable finite batch checker

`AHVRSupportExecutableCertificates.lean` replaces the proof-carrying cutoff table by finite raw data indexed exactly by

```text
{p : Nat | p is prime, 2 < p, p <= X}.
```

The raw type and its single Boolean checker are

```text
RawPrimeCoalescenceBatch X
RawPrimeCoalescenceBatch.check
```

and the checker satisfies

```text
batch.check = true <-> batch.Valid.
```

At each cutoff:

```text
Nonempty (CheckedRawPrimeCoalescenceTable X)
  <-> exists batch : RawPrimeCoalescenceBatch X,
       batch.check = true.
```

Accepted batches across all cutoffs are packaged as

```text
CheckedRawPrimeCoalescenceBatchFamily.
```

Under the Mazur/AHVR premises:

```text
PublishedOrdinaryCollatz
  <-> Nonempty CheckedRawPrimeCoalescenceBatchFamily.
```

## Cofinal executable batches

`AHVRSupportCofinalExecutableCertificates.lean` proves that accepted batches are monotone under restriction: a checked batch at cutoff `Y` restricts to a checked batch at every `X <= Y`.

Therefore batches are not required at every cutoff. It is sufficient to have accepted batches at arbitrarily large cutoffs:

```text
CofinalCheckedPrimeCoalescenceBatches
```

meaning that for every threshold `X0` there exists some `Y >= X0` and a raw batch at `Y` whose Boolean checker returns `true`.

The module proves

```text
Nonempty CheckedRawPrimeCoalescenceBatchFamily
  <-> CofinalCheckedPrimeCoalescenceBatches.
```

It also packages the same condition as an actual sequence:

```text
CheckedRawPrimeCoalescenceCofinalSequence
```

whose `n`th accepted batch has cutoff at least `n`. No monotonicity between consecutive sequence entries is needed. The exact endpoint is

```text
PublishedOrdinaryCollatz
  <-> CofinalCheckedPrimeCoalescenceBatches
  <-> Nonempty CheckedRawPrimeCoalescenceCofinalSequence
```

under `MazurPublishedOrdinaryDensity` and `FixedWindowVarianceRate`.

This is the most economical finite certification front door currently in the branch: an unbounded sequence of independently accepted finite batches suffices.

## Endpoint equivalence

The certificate endpoint is identified with the orbit-minimum and ordinary-map endpoints:

```text
Certificate.PositiveCollatz
  <-> OrbitMinimumCollatz
  <-> PublishedOrdinaryCollatz.
```

Under the published Mazur density interface and AHVRPNT fixed-window variance input, the front doors include:

```text
PublishedOrdinaryCollatz
  <-> Nonempty Certificate.PrimeDescentGenerator

PublishedOrdinaryCollatz
  <-> Nonempty Certificate.CheckedRawPrimeDescentGenerator

PublishedOrdinaryCollatz
  <-> forall X, Nonempty (CheckedRawPrimeCoalescenceTable X)

PublishedOrdinaryCollatz
  <-> Nonempty CheckedRawPrimeCoalescenceBatchFamily

PublishedOrdinaryCollatz
  <-> CofinalCheckedPrimeCoalescenceBatches

PublishedOrdinaryCollatz
  <-> Nonempty CheckedRawPrimeCoalescenceCofinalSequence.
```

Principal-sharp variants replace `FixedWindowVarianceRate` by

```text
SharpPrincipal.PrincipalSharp
+ RHToContinuousDyadicVariance.
```

## Analytic extraction of certificate existence

`AHVRSupportAnalyticCertificateBridge.lean` and the cofinal executable layer compose the canonical moving pair-coalescence mass route with the certificate front door. The premises

```text
MazurPublishedOrdinaryDensity
+ FixedWindowVarianceRate
+ CollatzNativePairCoalescenceMassZero
```

imply:

```text
PrimeCoalescenceDescent
Nonempty Certificate.PrimeDescentGenerator
Nonempty Certificate.CheckedRawPrimeDescentGenerator
forall X, Nonempty (CheckedRawPrimeCoalescenceTable X)
Nonempty CheckedRawPrimeCoalescenceBatchFamily
CofinalCheckedPrimeCoalescenceBatches
Nonempty CheckedRawPrimeCoalescenceCofinalSequence.
```

The extraction is logical and classical. It proves existence but does not provide a practical search algorithm or a numerical complexity bound.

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

On the second route, the basin generator is replaced by Mazur's density amplification and the prime/integer total-variation bridge.

## Evidence boundary

A compile pass for this package would verify only the conditional Lean composition at its exact source revision. It would not construct a global prime-descent stream, prove the Mazur provider, prove the variance provider, or establish unconditional Collatz. The finite-table, finite-batch, and cofinal-sequence equivalences are logical certification interfaces, not claims that the required infinite family has been generated.
