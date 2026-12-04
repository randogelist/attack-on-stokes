# Attack on Stokes

## MMSM · canonical B-Tier tree

**[B-Tier-Lean-Tree-Mirror](B-Tier-Lean-Tree-Mirror/)** is the single B-Tier
entry point for

\[
\forall d\ge2,\quad \Omega\in\{\mathbb T^d,\mathbb R^d\},\quad
\forall \nu>0:
\qquad A_\infty\subseteq\operatorname{Reg}_\infty,
\quad \mu_{d,\Omega}(A_\infty)=1.
\]

For each dimension and domain, one centered full-support Gaussian law is fixed
before viscosity, horizon, or certificate budget is varied. The exceptional
set may be nonempty and may depend on viscosity.

## Live spine

```text
MMSM/Core
  fixed context, selected model, frontier, null-gap lemmas
        ↓
MMSM/Native
  M4 → M3 → M1/M2 → compatible global representation
        ↓
        ├── MMSM/Windows
        │     finite sections → all-window mass → null realization gap
        │
        └── MMSM/Actions
              physical failure null → regular-trace gap null
        ↓
MMSM/Frontier
  one route per (dimension, domain, viscosity) → MMSM
```

Canonical imports:

```lean
import BTierLeanTreeMirror
import BTierLeanTreeMirror.MMSM
```

The earlier parallel B-Tier roots, copied source trees, and duplicate planning
layers have been removed from the working tree after consolidation. Their exact
contents remain available in Git history.

## Mathematical boundary

The mirror is a B-Tier conditional tree, not an unconditional MMSM proof. Every
quantified cell still needs:

1. a native `NativeSpine` supplying exact-readout soundness;
2. measurability of the selected global trace image;
3. either a finite-window route or a fixed-law action route.

M5/M6 remain the geometric rib. M7 universal admission, M8 accessible-endpoint
obstruction, DU/EH, domain transfer, changing-law Measureman, M9/M10, and M11
remain lateral unless a concrete cell explicitly uses them.

First specialization:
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

No assistant-local Lean, Lake, or kernel audit is permitted. New work checks use
an explicitly assigned native E-worker through the private scheduler described
in [CI_WORKFLOW.md](CI_WORKFLOW.md). A work pass, theorem audit, final
certification, database admission, and published binary are separate states.

[Evidence and scope](docs/FORMALIZATION.md) ·
[Mathlib import index](MATHLIB_IMPORTS.md) ·
[machine workflow contract](ci/workflow.json) ·
[historical README](archive_readme)
