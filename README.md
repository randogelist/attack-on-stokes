# Attack on Stokes

## MMSM · canonical B-Tier tree

**[B-Tier-Lean-Tree-Mirror](B-Tier-Lean-Tree-Mirror/)** is now the single
B-Tier entry point for

\[
\forall d\ge2,\quad \Omega\in\{\mathbb T^d,\mathbb R^d\},\quad
\forall \nu>0:
\qquad A_\infty\subseteq\operatorname{Reg}_\infty,
\quad \mu_{d,\Omega}(A_\infty)=1.
\]

For each dimension and domain, one centered full-support Gaussian law is fixed
before viscosity, horizon and certificate budget are varied.  The exceptional
set may be nonempty and may depend on viscosity.

### Consolidated structure

```text
common fixed-law objects
  → M4 ambient critical Stokes graph
  → M3 exact ordinary NSE readout
  → M1/M2 representation of the already-regular domain
  → compatible selected global model
  → finite-window route OR fixed-law action route
  → per-cell frontier
  → all dimensions, both domains, all positive viscosities
```

The canonical Lean entry points are:

```lean
import BTierLeanTreeMirror
import BTierLeanTreeMirror.MMSM
```

[Tree](B-Tier-Lean-Tree-Mirror/TREE.md) ·
[Source map](B-Tier-Lean-Tree-Mirror/SOURCE_MAP.md) ·
[Migration](B-Tier-Lean-Tree-Mirror/MIGRATION.md) ·
[Manifest](B-Tier-Lean-Tree-Mirror/MIRROR_MANIFEST.json)

### Incorporated sources

| Canonical location | Content |
|---|---|
| `Derivations/NativeRepresentation` | former `B-Tier-Major`: GGH representation, M7/M8 and forced derivations |
| `Sources/DeterministicSupply` | former `B-Tier-Mejor`: QFB, Fourierman, transfer and Measureman supplies |
| `Sources/SelectedTorus3` | former `B-Tier-Major-Major`: selected T3 law, witnesses, windows and action chain |
| `BTierLeanTreeMirror/MMSM` | manually merged all-dimensional E0–E6 Lean logic |
| `History/AllDimensionsOriginal` | exact pre-merge all-dimensional source tree |

The four former parallel top-level roots have been retired. Their exact source
content remains inside the mirror and in Git history.

## Current mathematical boundary

The mirror is a B-Tier conditional tree, not an unconditional MMSM proof.
Every dimension/domain/viscosity cell still needs native model realization,
measurable exact-readout soundness, and either a discharged window route or a
discharged fixed-law action route.

M5/M6 remain the geometric rib. M7 universal admission, M8 accessible-endpoint
obstruction, DU/EH, domain transfer, changing-law Measureman, M9/M10 and M11
remain lateral unless a concrete cell explicitly uses them.

**First specialization:**
[T3_STRONG_MEASUREMAN](endpoints/T3_STRONG_MEASUREMAN_PLAN.md) ·
[3D theorem register](endpoints/STRONG_MEASUREMAN_THEOREMS.md) ·
[project endpoint graph](endpoints/MAIN_FRONTIER.json)

## Wider project

[Project goal](PROJECT_GOAL.txt) ·
[Unforced GGH](docs/UNFORCED.md) ·
[GGH characterisation](docs/CHARACTERISATION.md) ·
[Forced and arithmetic branches](docs/FORCED.md) ·
[PriorityBase](PriorityBase/README.md) ·
[parallel bridge workflow](parallel-bridge-workflow/README.md)

## Formalization and evidence

No assistant-local Lean, Lake or kernel audit is permitted. New work checks use
an explicitly assigned native E-worker through the private scheduler described
in [CI_WORKFLOW.md](CI_WORKFLOW.md). A work pass, theorem audit, final
certification, database admission and published binary are separate states.

[Evidence and scope](docs/FORMALIZATION.md) ·
[Mathlib import index](MATHLIB_IMPORTS.md) ·
[machine workflow contract](ci/workflow.json) ·
[historical README](archive_readme)
