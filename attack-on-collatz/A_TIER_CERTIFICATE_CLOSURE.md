# Collatz A-Tier constructive certificate closure

## Classification

This package is a source-level soundness receiver. It does **not** assert that
the two global certificates have been constructed, and it does not promote a
source commit or a native work pass to an unconditional Collatz proof.

Exact package and target:

```text
package: attack-on-collatz
target:  +AttackOnCollatz.CertificateClosure:leanArts
root:    AttackOnCollatz.COLLATZ_A_TIER_CONSTRUCTIVE_CERTIFICATE_CLOSURE
```

The module is intentionally not imported by the aggregate
`AttackOnCollatz.lean` front door before native verification.

## Closed logical chain

The existing certificate spine proves

```text
BasinPrimeGenerator
+ PrimeDescentGenerator
=> PositiveCollatz.
```

The new modules replace both generator inputs by finite proof-carrying objects:

```text
EffectiveAHVRPNTBasinPrime
+ PrimeDefectMajorant k
=> PositiveCollatz.
```

The exact root endpoint is

```lean
AttackOnCollatz.COLLATZ_FROM_EFFECTIVE_AHVRPNT_AND_PRIME_DEFECT_MAJORANT
```

with the frozen alias

```lean
AttackOnCollatz.COLLATZ_A_TIER_CONSTRUCTIVE_CERTIFICATE_CLOSURE
```

## 1. Effective AHVR basin-prime window

For each positive target `a` with `a % 3 != 0`, a
`BasinPrimeWindowCert a` contains:

- a finite set of candidate integers;
- an exact step count for each candidate;
- a checked equality showing that every candidate reaches `a`;
- a proof that the prime-filtered candidate set has positive cardinality.

The finite extraction theorem

```lean
Certificate.BasinPrimeWindowCert.toBasinPrimeCert
```

selects a prime from the nonempty filtered set and returns its exact orbit
witness. No density limit, asymptotic selection, or untrusted search result is
used after this point.

The global constructive AHVR target is

```lean
Certificate.EffectiveAHVRPNTBasinPrime
```

which is definitionally a generator of such finite windows. The analytic
Mazur/AHVR branch must therefore finish with an explicit finite interval or
selector window whose certified prime count is positive.

## 2. Finite prime-defect majorant

A `PrimeDefectMajorant k` contains a finite state system on `Fin k`:

- a state assignment for every prime label;
- a natural-valued rank table;
- a finite predecessor set for every state;
- a proposition identifying unresolved defect states;
- strict rank decrease on every predecessor edge;
- propagation of every defect to a lower-ranked defect;
- capture of every prime lacking a strict smaller-prime coalescence witness.

The theorem

```lean
Certificate.PrimeDefectMajorant.noDefect
```

uses strong induction on the natural rank. A defect would generate another
defect of smaller rank, which is impossible. Consequently every prime above
`2` has a `PrimeDescentCert`, and

```lean
Certificate.PrimeDefectMajorant.toPrimeDescentGenerator
```

supplies the generator required by the original soundness kernel.

This is the proof-carrying form of `PRIME_DEFECT_MAJORANT_CERTIFICATE`. A later
raw format may encode the rank table and transition relation as arrays or edge
lists; Lean need only check the finite rank inequalities and the coverage
bridge.

## 3. Complete constructive implication

The internal proof path is

```text
finite AHVR selector window
  -> explicit prime entering every admissible basin

finite ranked defect majorant
  -> strict smaller-prime coalescence for every prime above 2

strict prime descent
  -> every prime reaches 1 by strong induction on the prime label

modulo-three escape
  -> every positive Collatz orbit reaches an admissible basin target

basin-prime coalescence
  -> every positive input reaches 1.
```

No prime-density-zero assertion, probabilistic conclusion, or universal
Collatz hypothesis is inserted into the receiver.

## 4. Remaining mathematical obligations

### C1 — effective basin-prime production

Construct `EffectiveAHVRPNTBasinPrime`. In particular, for every admissible
`a`, the AHVR/Mazur calculation must terminate in finite data proving

```text
0 < card {p in candidates | Nat.Prime p}
```

and exact orbit paths from all listed candidates to `a`.

A positive natural-density statement alone is insufficient. The selector must
retain arithmetic mass in prime-admissible classes, control its moving
conductor/effective character dimension, and produce an explicit positive
finite prime count.

### C2 — prime-defect ranked elimination

Construct one finite `PrimeDefectMajorant k`. The substantive coverage theorem
must prove that any prime without a smaller-prime coalescence certificate is
captured by a defect state, and that each such state forces a strictly lower
one according to the checked finite transition system.

The root/nonroot sieve and Mersenne-prime graph may be used to compress the
state space, but root density alone does not establish the `captures` or
`propagates` fields.

## 5. Relation to the `20 mod 27` first-return route

The independently developed `frontier-super-cofinal` first-return certificate
has the same finite-ranking pattern:

```text
bad section return
  -> listed state edge
  -> strict rank decrease
  -> contradiction.
```

The present prime-defect majorant instead ranks unsupported-prime states. The
two routes are compatible and may eventually share a generic finite-ranked
obstruction eliminator. They remain separate source packages here; neither
route is silently used as evidence for the other.

## 6. Trust and evidence boundary

External C, Python, or search programs may propose candidate windows, rank
tables, transitions, primes, and orbit lengths. They are not trusted. The Lean
kernel consumes only proof-carrying values or Boolean-checked finite data whose
soundness has been proved.

Current status:

```text
source preparation: prepared
native work: not submitted; no worker assigned for this target
final certification: none
database admission: none
published certified binary: none
```

No assistant-local Lean, Lake, kernel audit, or fallback execution is part of
this source batch.
