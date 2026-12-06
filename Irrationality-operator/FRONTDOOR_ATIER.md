# FRONTDOOR — strict A-Tier

## Certified theorem

FRONTDOOR has completed the strict A-Tier transaction for the frozen root

```lean
theorem NumberTheory.Frontdoor.frontdoor_native
    (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
```

at source commit `0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`, package
`Irrationality-operator`, target `+Frontdoor.WorkCheck:leanArts`, Lean
`v4.33.0`, and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
The theorem-level audit reports only `propext`, `Classical.choice`, and
`Quot.sound`; neither historical FRONTDOOR research axiom nor `sorryAx`
appears.

## Registered strict transaction

The immutable strict request
`frontdoor-strict-atier-20261206-r2-e05` was registered on the persistent
native Debian WSL2 worker `leaner-e-05`. Its registration identity is

```text
sha256:b497913d6c1424c08c8dcd82d1cf8bca3b2c2c5253d85c2f1443bc5efb57be82
```

The manager used the trusted Ed25519 identity with fingerprint

```text
SHA256:rl+AviDZJMGwAwGzgzV+bPWAkmbiULAjEfCGPREDSds
```

and bound the exact source tree, environment, assignment, lease, epoch,
target, theorem and publication plan.

Run `47708572553` completed the registered production stages:

- registration job `146268709801`;
- compiler 1 job `146268826364`;
- compiler 2 job `146269133343`;
- success-lock, packaging, readback and database-admission job `146269295152`.

Both compiler checks re-elaborated `Frontdoor/WorkCheck.lean` under the same
registration binding. Their native output inventories agreed.

## Success lock, package and catalog

The atomic success lock is

```text
sha256:2d8d0fbd75a0042674811a6520de993c080573db73991809bf6d767c3b3c2573
```

The signed final certificate is

```text
sha256:13b3bcbff48c4e61a9113657663d047bd6375ffd3dbaba79cb0201bec669c01d
```

The deterministic native binary package is 10,086,400 bytes with identity

```text
sha256:405411b54e6b5ff64501e38018b2c3ae1160c01d0ac5cfda15e719d9505fd1c0
```

It was admitted to the persistent native E catalog, read back byte-for-byte,
and imported in a fresh consumer with the proof sources absent. The fresh
consumer again resolved the theorem and printed exactly

```text
[propext, Classical.choice, Quot.sound]
```

The catalog readback marked the package eligible for strict supply only after
the terminal publication transaction completed.

## Strict publication

The preserved working branch is `main`. The strict publication branch is
`main_unconditional`.

Its sole certification commit is

```text
6a0bcf2e89d55c7acd2d55e646d0e1d99eb5806c
```

with required parent

```text
0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6
```

and tree

```text
ee888789851513bbc91b339b1900b6acf495c2ce
```

The only added path is [`A_TIER/FRONTDOOR.json`](../A_TIER/FRONTDOOR.json) on
`main_unconditional`. Its flag identity is

```text
sha256:3d5a05d81921bc6be5dd277a420b2dcc5f02b355f53d2857190b76cf318d7fda
```

Run `47708938710`, job `146269890489`, independently checked the branch parent,
tree, changed path, metadata, native database object and packaged binary. It
then performed another source-hidden binary import.

## Signed terminal receipt

The terminal receipt is classified `A_TIER` and has identity

```text
sha256:801fe393f85863b3994674ebf7e694cb7c3ceff728af4b31a2e9f0d76b0577b8
```

Its verified SSH-signature object has identity

```text
sha256:96eaf7e77c3ebdb750b4d865b86bd02e54ce52728bce5297fc4b6a22f3e5e06b
```

The complete receipt, including the public key, signature bytes, package,
certificate, success-lock, registration and publication bindings, is recorded
in [`FRONTDOOR_ATIER_TERMINAL.json`](FRONTDOOR_ATIER_TERMINAL.json).

## Status

```text
FRONTDOOR: A_TIER
remaining gates: none
external mathematical obligations: none
research axiom dependencies: none
sorryAx dependency: none
strict package eligible for supply: yes
```
