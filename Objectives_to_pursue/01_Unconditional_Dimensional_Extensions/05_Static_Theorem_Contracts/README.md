# Static theorem contracts · U00–U04

**Branch:** `main`  
**Macro target:** `GGH_REGULAR_REPRESENTATION`  
**Active mesoscopic target:** `DIMENSIONAL_REGULAR_DOMAIN_REPRESENTATION_FOUNDATION`  
**Status:** exact static specifications; no Lean compilation or theorem evidence

This packet turns the first part of the dimensional roadmap into source-facing
contracts.  It freezes theorem scope before Lean implementation begins.

## Contracts

| Contract | Target | Depends on |
|---|---|---|
| [U00](U00_NATIVE_CONTEXT.md) | native dimension/domain context and scope discipline | — |
| [U01](U01_FOURIER_CORES.md) | periodic and Euclidean smooth solenoidal Fourier cores | U00 |
| [U02](U02_GAUSSIAN_LAWS.md) | one fixed full-support Gaussian law on each probability core | U01 |
| [U03](U03_MAXIMAL_FRONTS.md) | local theory, maximal fronts and the independent two-dimensional global specialization | U00, U01 |
| [U04](U04_CUTOFF_REFERENCES.md) | global periodic Galerkin and Euclidean Friedrichs reference families | U01, U03 |

[Anchor map](ANCHOR_MAP.md) records the existing declarations that constrain
the new statements.  [CONTRACTS.json](CONTRACTS.json) is the machine-readable
register.

## Scope rule

The contracts deliberately keep these data classes distinct:

```text
GGH periodic       C∞_{σ,0}(Tᵈ)
GGH Euclidean      H∞_σ(Rᵈ) ∩ L², with all declared derivative integrability
probability core   C∞_{σ,0}(Tᵈ) or S_σ(Rᵈ)
domain transfer    periodic smooth data or Euclidean solenoidal Schwartz data
QFB                solenoidal energy data
```

A theorem on one row cannot be imported at another scope without an explicit
adapter theorem.

## Domain rule

Periodic and whole-space statements are specialized first and unified only
at the level of a proposition or interface that preserves their different:

- Fourier measures;
- low-frequency conventions;
- datum types;
- pressure gauges;
- cutoff systems;
- solution records.

In particular, a Euclidean bounded Fourier band is not finite dimensional.

## Evidence boundary

These files freeze mathematical and source contracts only.  They do not claim:

- a Lean source candidate;
- a remote WSL-Leaner pass;
- theorem-level axiom evidence;
- final certification;
- universal smooth-data regularity;
- fixed-law probability-one regularity.

The next source-preparation step is to translate U00 into
`Spine/Dimensional/NativeContext.lean`, using existing project definitions
rather than creating a parallel physical model.
