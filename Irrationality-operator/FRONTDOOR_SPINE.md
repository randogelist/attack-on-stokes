# FRONTDOOR — certified proof spine

## Strict A-Tier endpoint

The fixed theorem is

```lean
theorem NumberTheory.Frontdoor.frontdoor_native
    (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
```

at frozen source commit
`0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`.
The legacy `frontdoor_of_project_axioms` name delegates to the same native
theorem. The theorem-level audit reports exactly `propext`,
`Classical.choice`, and `Quot.sound`; neither historical FRONTDOOR research
axiom nor `sorryAx` occurs.

FRONTDOOR has completed the strict A-Tier transaction. The terminal receipt
is recorded in [FRONTDOOR_ATIER_TERMINAL.json](FRONTDOOR_ATIER_TERMINAL.json),
and the complete certification narrative is in
[FRONTDOOR_ATIER.md](FRONTDOOR_ATIER.md).

## Fixed theorem

For every natural base `b ≥ 2` and every real `s ∈ [0,1]`, the explicitly
defined family `H b s` is compact and perfect, has cardinality continuum,
is contained in the irrational points of `(1/(b+1),1/b)`, contains the
independently defined common anchor, and has Hausdorff dimension `s`. The
families are strictly nested in `s`. Their endpoints are the independently
defined binary and full families. For every `0 < s < 1`, the critical
`s`-dimensional Hausdorff measure is positive and finite.

[FRONTDOOR_NATIVE.md](FRONTDOOR_NATIVE.md) gives the mathematical
construction and proof route. [Definitions.lean](Frontdoor/Definitions.lean)
contains the exact target structure; no field or quantifier was weakened.

| Layer | Native ingredients | Output |
|---|---|---|
| Arithmetic edges | Denominators, alphabet clipping, cubic growth, finite-prefix clearing | Actual admissible digits and exact integer numerators |
| Arithmetic bridge | Variable tail, localization, existing E01 soundness, existing B10 summability | Uniform positive integer residuals, irrationality, common anchor |
| Topology bridge | Uniform convergence on a compact finite-digit product; late digit perturbation | Compactness, perfectness, continuum cardinality |
| Scale edges | Eventual clipping and summable cubic, ceiling, and floor logarithmic errors | A finite positive limit for the actual cylinder quantity |
| Upper-measure bridge | Actual finite-prefix intervals and the scale limit | Finite critical Hausdorff measure |
| Coding edges | Uniform product law, finite-prefix separation, interval grid count | Full probability mass and a quantitative interval bound |
| Lower-measure bridge | Adjacent scales, zero singleton masses, Hausdorff comparison | Positive critical Hausdorff measure |
| Dimension and assembly | Positive finite interior measure, nesting, endpoint comparison | Exact dimensions on `[0,1]`, strict nesting, full `Statement` |
| Native endpoint audit | Public entry point and six transitive axiom inspections | Axiom-clean native root |
| Registered compiler pair | Two serial re-elaborations under one assignment, lease, epoch, source and environment | Matching PASS receipts and equal output inventories |
| Finalization | Success lock, deterministic `.olean` package, source-hidden import, catalog admission and signatures | Final certificate and database readback |
| Strict publication | One-file commit on `main_unconditional`, exact frozen parent and independent readback | Signed terminal `A_TIER` receipt |

The quantitative strengthening `concrete_scale_product_limit` proves that
the actual count-times-width-to-the-`s` quantity tends to an explicit
positive exponential constant. The upper proof uses this to bound the
Hausdorff measure; it does not identify that cylinder quantity with the
measure itself.

## Historical interfaces and actual dependencies

The two research declarations remain in `ProjectInputs.lean` as historical
interfaces. The certified endpoint invokes neither one. Concrete
convergence, residuals, topology, probability and Hausdorff estimates supply
all assembly certificates. The primary endpoint requires only the base and
`2 ≤ b`.

A source-free native supply test also succeeded: the compiled library was
attached through a symbolic link, the original project library path was
removed from `LEAN_PATH`, and `Frontdoor.lean`, `Frontdoor/` and
`Intermediate/` were hidden. A fresh consumer still imported `Frontdoor`,
resolved the endpoint, and reported exactly the same three foundational
axioms.

## Strict certification evidence

The immutable strict request was
`frontdoor-strict-atier-20261206-r2-e05` in Test run `47708572553`.

- registration: job `146268709801`;
- compiler 1: job `146268826364`;
- compiler 2: job `146269133343`;
- success-lock, package, fresh import, certificate and database admission:
  job `146269295152`.

The resulting identities are:

```text
registration     sha256:b497913d6c1424c08c8dcd82d1cf8bca3b2c2c5253d85c2f1443bc5efb57be82
success lock     sha256:2d8d0fbd75a0042674811a6520de993c080573db73991809bf6d767c3b3c2573
final certificate sha256:13b3bcbff48c4e61a9113657663d047bd6375ffd3dbaba79cb0201bec669c01d
binary package   sha256:405411b54e6b5ff64501e38018b2c3ae1160c01d0ac5cfda15e719d9505fd1c0
```

The strict branch is `main_unconditional`. Its certification commit is
`6a0bcf2e89d55c7acd2d55e646d0e1d99eb5806c`, with exact parent
`0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`; its only added path is
`A_TIER/FRONTDOOR.json`.

Publication and binary readback completed in Test run `47708938710`, job
`146269890489`. The signed terminal identities are:

```text
terminal receipt sha256:801fe393f85863b3994674ebf7e694cb7c3ceff728af4b31a2e9f0d76b0577b8
signature        sha256:96eaf7e77c3ebdb750b4d865b86bd02e54ce52728bce5297fc4b6a22f3e5e06b
```

The native catalog classifies the package as `A_TIER`, verifies its readback,
and marks it eligible for strict supply.

## Foundation and scope

Lean remains `leanprover/lean4:v4.33.0`, Mathlib remains
`db584cd6d46c92f209a44c0f1c829460d327499d`, and the retained provider pin is
`286f544daf68c3dbb0aba5f3493f105d92157d78`. Lean/Lake execution and kernel
inspection occurred only on the assigned native E-backed WSL Leaner worker;
no assistant-local Lean or Lake execution occurred.

The certified target does not assert transcendence, non-Liouville
properties, particular irrationality exponents, positive finite endpoint
measures, density over all reals, or a classification of constructible
numbers. Those are separate theorem targets.

**Status: `A_TIER`; remaining certification gates: none.**
