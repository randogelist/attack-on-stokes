# Attack on Stokes

## MMSM · canonical B-Tier spine

The single B-Tier entry point is
[`B-Tier-Lean-Tree-Mirror`](B-Tier-Lean-Tree-Mirror/).

Its target is

\[
\forall d\ge2,\quad \Omega\in\{\mathbb T^d,\mathbb R^d\},\quad
\forall \nu>0:\qquad
A_\infty\subseteq\operatorname{Reg}_\infty,
\quad \mu_{d,\Omega}(A_\infty)=1.
\]

One probability law is fixed for each dimension and domain before viscosity,
horizon, or certificate budget is varied.

```text
native exact-readout spine
  → finite-window coverage OR fixed-law action coverage
  → one frontier cell
  → all dimensions, both domains, all positive viscosities
```

The complete live B-Tier logic is now in one source file:

```text
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean
```

Canonical import:

```lean
import BTierLeanTreeMirror
```

The remaining analytical obligations are native model realization, measurable
exact-readout admission, and one discharged coverage route for every quantified
cell. This organization does not promote proof or certification status.

## Project references

[Project goal](PROJECT_GOAL.txt) ·
[Unforced GGH](docs/UNFORCED.md) ·
[GGH characterisation](docs/CHARACTERISATION.md) ·
[Endpoint graph](endpoints/MAIN_FRONTIER.json) ·
[3D Strong Measureman register](endpoints/STRONG_MEASUREMAN_THEOREMS.md) ·
[PriorityBase](PriorityBase/README.md)

## Verification boundary

New Lean work checks require an explicitly assigned native E-worker through
[CI_WORKFLOW.md](CI_WORKFLOW.md). A work pass, theorem audit, final certification,
database admission, and publication are distinct states.
