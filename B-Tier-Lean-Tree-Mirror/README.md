# B-Tier-Lean-Tree-Mirror

**Target:** B-Tier · MMSM in every finite dimension `d ≥ 2`, on both
`T^d` and `R^d`, for every positive viscosity.

This directory is the canonical, non-destructive mirror of the B-Tier goal
structure obtained by reparsing `attack-on-stokes`.

It merges the logical content of:

- [`B-Tier-Major`](../B-Tier-Major): native GGH representation, geometry,
  constructive coverage, obstruction, and the separate forced branch;
- [`B-Tier-Mejor`](../B-Tier-Mejor): QFB, domain transfer, Fourierman, and
  Measureman analytical supplies;
- [`B-Tier-Major-Major`](../B-Tier-Major-Major): selected fixed-law models,
  finite windows, physical actions, T3 specialization, and the 21 paper nodes;
- [`MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS):
  the existing E0--E6 conditional all-dimensional assembly.

The original theorem declarations remain authoritative. This mirror does not
copy or rename them. Instead, it supplies one collision-free Lean contract tree
and an explicit source map.

## Frozen capstone

For each finite `d ≥ 2` and each domain `Ω ∈ {T^d, R^d}`, choose one centered
full-support Gaussian law `μ_(d,Ω)`, fixed before viscosity, horizon, or budget.
For every positive viscosity, the target cell is

```text
A_infinity(d, Ω, ν) ⊆ Reg_infinity(d, Ω, ν)
and
μ_(d,Ω)(A_infinity(d, Ω, ν)) = 1.
```

The exceptional set may be nonempty. Universal exact admission is the stronger
lateral M7 question, not part of this capstone.

## Reparsed load-bearing chain

```text
F0  common context + one fixed law
 |
 v
F1  M4 ambient critical Stokes graph
 |
 v
F2  M3 exact ordinary NSE readout
 |
 v
F3  M1/M2 representation of the already-regular domain
 |
 v
F4  compatible selected global GGH model
 |
 +---------------------------+
 |                           |
 v                           v
window route                 action route
finite sections              physical cutoff criterion
window mass                  fixed-law action estimate
selected realization         regular-trace lift
 |                           |
 +-------------+-------------+
               |
               v
F5  per-cell Frontier: soundness + probability one
               |
               v
F6  assemble every d, both domains, every positive ν
```

M5/M6 attach to the native representation trunk as the geometric rib. DU/EH,
M7/M8, directed transfer, changing-law Measureman, M9/M10, and M11 remain
visible but are not silently made prerequisites of MMSM.

## Lean layout

The exact project folder is hyphenated. The valid Lean namespace inside it is
`BTierLeanTreeMirror`.

- [`BTierLeanTreeMirror.lean`](BTierLeanTreeMirror.lean) — single import;
- [`BTierLeanTreeMirror/Core.lean`](BTierLeanTreeMirror/Core.lean) — quantified
  cases, final claim, and the 21-node dependency graph;
- [`BTierLeanTreeMirror/Native.lean`](BTierLeanTreeMirror/Native.lean) —
  M4 → M3 → M1/M2 → globalization, geometry, and Mejor supply contracts;
- [`BTierLeanTreeMirror/Routes.lean`](BTierLeanTreeMirror/Routes.lean) — window
  and action routes;
- [`BTierLeanTreeMirror/Assembly.lean`](BTierLeanTreeMirror/Assembly.lean) —
  one-cell closure and the all-dimensional logical capstone;
- [`BTierLeanTreeMirror/SourceMap.lean`](BTierLeanTreeMirror/SourceMap.lean) —
  Lean-readable canonical source anchors;
- [`TREE.md`](TREE.md) — full structural explanation;
- [`SOURCE_MAP.md`](SOURCE_MAP.md) — manual source-to-node merge;
- [`MIRROR_MANIFEST.json`](MIRROR_MANIFEST.json) — machine-readable graph.

The library uses Lean core only. This is intentional: it can represent the
project-level theorem obligations without importing duplicate theorem names or
promoting historical evidence.

## Closure interface

`AllDimensionsAssembly.closes` is a purely logical theorem. An application
must construct one `CellAssembly` for every indexed triple. Each cell requires:

1. the native representation/globalization trunk;
2. one fixed law, completed measurability, and selected-readout soundness;
3. either a complete `WindowRoute` or a complete `ActionRoute`;
4. the native bridge from that route to the exact cell claim.

The theorem packages those supplied cells into the universal MMSM statement.
It does not discharge any native analytical premise.

## Status boundary

- Source organization: prepared in this directory.
- Lean/Lake execution by the assistant: **not performed**.
- Native E-worker compilation: **not requested or assigned**.
- Theorem audit, A-Tier status, final certification, database admission, and
  published binary status: **unchanged**.
- Existing evidence remains scoped to its exact historical source.

The nested package is pinned to the repository's Lean version. Its intended
entry point is `BTierLeanTreeMirror`, but this commit itself carries no compiler
receipt.
