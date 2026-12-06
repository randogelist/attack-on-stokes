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
The first exact native work check passed on `leaner-e-05` and the theorem-level
axiom inspection reported only `propext`, `Classical.choice`, and `Quot.sound`.

## Second exact compiler check

A second immutable check of the same source, package, and target has been
submitted to `leaner-e-09` as
`frontdoor-dual-certification-workcheck-20261206-r1-e09`. This is deliberately
the same root and audit target rather than a nearby bridge or a later source
revision.

## Why this is not yet a full A-Tier receipt

The pinned provider is
`randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`.
Its current state records the production coordinator as pending WSL
implementation, deployment as unverified, admission as disabled, and actual
registered workers as absent. Its workflow contract requires more than two
ordinary CI passes:

1. an authenticated immutable assignment and registered exclusive E-backed
   worker lease;
2. two compiler PASS results bound to the same current registered attempt,
   source, environment, epoch, lease and library lock;
3. an atomic success lock and durable packaging transaction;
4. an independently verified native E final certificate;
5. intact binary packaging and database admission;
6. native binary readback;
7. separately authorized strict source and metadata publication readbacks;
8. a signed terminal receipt.

The unified Test workflow is a native work-check route. It does not expose the
provider's five-operation production API and cannot create any of the latter
certification objects. No GitHub status, duplicate build, local execution,
manual metadata commit, or branch creation is treated as a substitute.

## Strict publication plan

The reserved destination is `main_unconditional`, created only after final
certification and database admission, with the working branch preserved. It
has not been created. This file is preparation metadata and does not reserve
or authorize that branch.

## Current state

`FRONTDOOR_ATIER_CANDIDATE.json` is the machine-readable fail-closed record.
The theorem remains a native, axiom-clean Soft A-Tier result until the pinned
provider runtime is implemented and the certification/admission transaction
can be executed. The candidate must then be registered without changing its
frozen theorem, source commit, foundation, or strict publication plan.
