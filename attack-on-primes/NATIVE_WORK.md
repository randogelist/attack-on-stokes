# Native work: selected prime

## Result

**Native work pass confirmed** for the full target
`+PrimeSeedWorkCheck:leanArts` on `Leaner-11`.

The request-bound native controller recorded `finished`, phase `build`,
`exit_code: 0`, at `2026-12-06T20:35:46.195037+00:00`.
The Lean output explicitly reports successful builds of
`PrimeSeedPrimality`, `PrimeSeedAdmissibility` and `PrimeSeedWorkCheck`.
This is actual compilation output, not merely a queue state or cache probe.

[Exact successful job](https://github.com/randogelist/test/actions/runs/47698402402/job/146236624795)
 · [Structured receipt](NATIVE_RESULT.json)

## Exact binding

- User assignment: worker 11 (`leaner-e-11`).
- Source repository: `randogelist/attack-on-stokes`.
- Source commit: `6060a31b60d4bceaf8d4f8cbfa4425a604606b72`.
- Package directory: `attack-on-primes`.
- Target: `+PrimeSeedWorkCheck:leanArts`.
- Request ID: `prime-admissibility-6060a31-e11-20261206t203320z`.
- Scheduler run: `47698402402`, attempt `1`.
- Job ID: `146236624795`.
- Native runner: `Leaner-11`, slot `11`.
- Native terminal result: build exit `0`.
- Pinned source configuration: Lean `4.33.0`, mathlib
  `db584cd6d46c92f209a44c0f1c829460d327499d`.

## Theorem-level axiom results

Lean's native report for
`PrimeSeedAdmissibility.RECORD_SUCCESSOR_PRIME` is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

Thus the theorem that `recordSuccessor` is prime has no task-specific
arithmetic axiom and no `sorryAx` dependency. These are the standard logical
axioms reported by Lean for the imported development.

The generic `MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR` and the explicit-input
`record_seed_admissible_of_prime` report the same three logical axioms.

Each of the following fixed-seed endpoints reports exactly those logical
axioms plus `PrimeSeedAdmissibility.RECORD_SEED_IS_PRIME`:

- `RECORD_SEEDED_ADMISSIBLE_PRIME`.
- `RECORD_SEEDED_LARGER_PRIME`.
- `RECORD_SEEDED_DIVISOR_CERTIFICATE`.
- `RECORD_SEEDED_PRIME_CHAIN`.

Consequently Q's primality passed without the seed-primality axiom. The
exact-order, progression, larger-than-seed and iterated growth results
passed with that single arithmetic axiom. The supplied-divisor criterion
retains its stated size and divisibility proof arguments.

## Separate minimal request

A separate request was also submitted for
`+PrimeSeedPrimalityWorkCheck:leanArts`:

- Request ID: `prime-primality-6060a31-e11-20261206t203320z`.
- [Job](https://github.com/randogelist/test/actions/runs/47698402402/job/146236624879).
- Worker: `leaner-e-11`.
- Submission acknowledged; last observed job metadata was `in_progress`.
- Its one-shot log read returned `BlobNotFound`; no terminal result is
  asserted for this separate request.

The successful full target already compiled the primality module and
printed its axiom report. That result does not depend on the separate
minimal request finishing.

Both immutable requests were published in
[submission commit 7dce0ff](https://github.com/randogelist/test/commit/7dce0ffb94ba0719095d4f3eb0d57a2183fd5e14).

## Evidence scope

The compiled source remains bound to commit `6060a31...`; this evidence
record is a later documentation update. The result is a native Lean work
pass with matching theorem-level axiom reports. Final provider certification,
database admission and binary publication have not been performed.

The selected factor remains unevaluated. This does not certify the entire
`2^P-1` as prime or establish a new computationally identified prime record.

No assistant-local Lean, Lake, kernel audit or explicit hashing was run.
Native output was read through the matching job log. No direct assistant
connection to the host's diagnostic endpoint is claimed.
