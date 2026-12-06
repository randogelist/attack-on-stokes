# FRONTDOOR strict A-Tier promotion

## Frozen theorem

The strict certification candidate is the already native-checked root

```lean
theorem NumberTheory.Frontdoor.frontdoor_native
    (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
```

at source commit `0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`, package
`Irrationality-operator`, target `+Frontdoor.WorkCheck:leanArts`, Lean
`v4.33.0`, and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
The theorem-level axiom inspection reports only `propext`,
`Classical.choice`, and `Quot.sound`.

## Two exact native work checks

The same frozen source, package, and work-check target passed on two assigned
native workers:

- `leaner-e-05`: request `frontdoor-workcheck-20261206-r1-e05`, run
  `47700591045`, job `146243562511`;
- `leaner-e-09`: request
  `frontdoor-dual-certification-workcheck-20261206-r1-e09`, run
  `47704874514`, job `146257064498`, exit code 0.

The second observation was a compatible native cache restoration. It is an
exact matching work pass, but it is not represented as a second compiler pass
inside a registered production-certification transaction.

## Native compiled-library mirror

The cached theorem can be supplied without migrating its proof sources.
A dedicated native validation restored the frozen endpoint closure and then:

1. created a symbolic link to the compiled `.lake/build/lib/lean` directory;
2. removed the original project library path from `LEAN_PATH`;
3. moved `Frontdoor.lean`, the complete `Frontdoor/` directory, and the
   complete `Intermediate/` directory out of the source package;
4. compiled an independent consumer containing only `import Frontdoor`,
   theorem checks, and axiom inspections.

This passed on `leaner-e-05` in run `47707435272`, job `146265160994`, with
terminal marker

```text
FRONTDOOR_NATIVE_OLEAN_MIRROR_PASS
```

Both imported endpoints retained exactly

```text
[propext, Classical.choice, Quot.sound]
```

with neither historical FRONTDOOR research axiom nor `sorryAx`. This validates
the intended native supply mechanism: a read-only compiled-library mirror can
attach the checked theorem as an opaque Lean constant while leaving its large
transitive proof-source tree behind.

The mirror imports theorems, not new axioms. Lean continues to preserve and
report the imported theorem's transitive axiom dependencies from the `.olean`
metadata.

## Why this is not yet a full A-Tier receipt

The pinned provider is
`randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`.
Its current state records the production coordinator as pending WSL
implementation, deployment as unverified, admission as disabled, and actual
registered workers as absent. Its workflow contract still requires:

1. an authenticated immutable assignment and registered exclusive E-backed
   worker lease;
2. compiler passes bound to the same current registered attempt, source,
   environment, epoch, lease and library lock;
3. an atomic success lock and durable packaging transaction;
4. an independently verified native E final certificate;
5. intact binary packaging and database admission;
6. native binary readback;
7. separately authorized strict source and metadata publication readbacks;
8. a signed terminal receipt.

The source-free mirror closes the dependency-attachment and transitive-source
migration concern. It does not manufacture the missing trusted coordinator,
success lock, theorem catalog, signing identity, or terminal receipt.

## Strict publication plan

The intended destination is `main_unconditional`, created only after final
certification and database admission, with the working branch preserved. It
has not been created. This file is preparation metadata and does not reserve
or authorize that branch.

## Current state

`FRONTDOOR_ATIER_CANDIDATE.json` is the machine-readable fail-closed record.
FRONTDOOR is a strict, native, axiom-clean candidate with a validated
source-free `.olean` supply path. Full A-Tier remains blocked only by the
undeployed pinned production certification and admission runtime.
