# Irrationality-operator

This Lake package contains several mathematical workstreams. The active
subprogram in this directory is **CLASSICAL_SCHANUEL**: the universal
classical conjecture for arbitrary finite Q-linearly independent complex
tuples. It is not a claim that the conjecture has been proved.

## Canonical target

- [SCHANUEL/README.md](SCHANUEL/README.md) — frozen classical statement,
  scope, and supporting-endpoint policy.
- [SCHANUEL/Statement.lean](SCHANUEL/Statement.lean) — exact Lean proposition
  interface; definitions only.
- [SCHANUEL/Spine/PROOF_SPINE.md](SCHANUEL/Spine/PROOF_SPINE.md) — universal
  finite-selection proof spine.
- [SCHANUEL/Spine/FDSP2_TO_SCHANUEL_DEPENDENCY.md](SCHANUEL/Spine/FDSP2_TO_SCHANUEL_DEPENDENCY.md)
  — parent-to-target dependency audit.
- [SCHANUEL/Adapters/FDSP2/README.md](SCHANUEL/Adapters/FDSP2/README.md)
  — FDSP₂ route and the missing arbitrary-tuple adapter.
- [SCHANUEL/Bridges/SCH-B0_FINITE_SELECTION.md](SCHANUEL/Bridges/SCH-B0_FINITE_SELECTION.md)
  — finite-generation equivalence (BX on paper; Lean verification pending).
- [SCHANUEL/Registry/](SCHANUEL/Registry/) — endpoint register, source map,
  and active B-Tier state.

## Intended FDSP₂ support chain

```
FDSP2_HYPERTRANSCENDENCE_GERMS
        ↓
FDSP2 analytic evaluation and generic specialization
        ↓
FDSP2_CLASSICAL_SCHANUEL_MATCH
        ↓
arbitrary-tuple adapter                                  OPEN
        ↓
CLASSICAL_SCHANUEL
```

The FDSP₂ parent and restricted classical-match endpoint have no Ax, RH, or
other conjectural premise in their theorem statements. Their source and
verification status must nevertheless be respected: the FDSP₂ package
describes itself as an unsubmitted source candidate, and the classical-match
PRELEAN audit records native elaboration obligations. “Unconditional” here
means no conjectural premise; it does not mean kernel-verified.

The missing adapter is not supplied by continuum cardinality, generic
specialization outside a countable exceptional set, or existence of some
good FDSP₂ tuple. It must handle every prescribed Q-linearly independent
tuple if this route is to prove classical Schanuel.

## Supporting programs (not universal premises)

| Directory | Role |
|---|---|
| `FDSP2_HYPERTRANSCENDENCE` | Structured functional-independence parent |
| `FDSP2_ANALYTIC_FOUNDATION` | Analytic specialization support |
| `FDSP2_CLASSICAL_SCHANUEL_MATCH` | Restricted classical lower bound n on FDSP₂ branch tuples |
| `PARTIAL_SCHANUEL` | Historical conditional Ax/excess-one route |
| `PARTIAL_PARTIAL_SCHANUEL` | Optional stronger paired-independence route |
| `FRONTDOOR_SPECIALISATION_2` | Shared FDSP₂ construction and definitions |

Other arithmetic and analytic workstreams remain in their existing
directories. Their Lean module paths are intentionally not moved during
this documentation reorganization: directory names determine module names
and are referenced by imports and Lake globs.

## Package configuration

- Toolchain: Lean 4.33.0.
- Lake configuration: [lakefile.toml](lakefile.toml).
- Default targets remain unchanged.
- Supporting libraries remain opt-in unless already configured otherwise.

The repository-wide project goal remains governed by
[../PROJECT_GOAL.txt](../PROJECT_GOAL.txt).
