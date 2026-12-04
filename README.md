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
selected global model
  → M4 → M3 → M1/M2 → exact-readout soundness
  → window provider OR fixed-law action provider
  → full selected mass
  → all dimensions, both domains, all positive viscosities
```

The complete live B-Tier logic is in one source file:

```text
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean
```

```lean
import BTierLeanTreeMirror
```

Every quantified cell still requires a native spine, measurability of the
selected admitted image, and one fixed-law full-mass provider. This organization
does not promote proof or certification status.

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