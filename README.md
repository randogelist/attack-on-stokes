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

The complete live B-Tier logic is in:

```text
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean
```

```lean
import BTierLeanTreeMirror
```

Every quantified cell still requires a native spine, measurability of the
selected admitted image, and one fixed-law full-mass provider. This
organization does not promote proof or certification status.

## Endpoint registers

[MMSM canonical endpoints](endpoints/MMSM_ENDPOINTS.md) ·
[MMSM machine register](endpoints/MMSM_ENDPOINTS.json) ·
[3D specialization register](endpoints/STRONG_MEASUREMAN_THEOREMS.md) ·
[broader M1–M11 frontier](endpoints/MAIN_FRONTIER.json)

The old E0–E6 and Major-Major paths are retired compatibility labels. The
canonical register records their replacements.

## Project references

[Project goal](PROJECT_GOAL.txt) ·
[Unforced GGH](docs/UNFORCED.md) ·
[GGH characterisation](docs/CHARACTERISATION.md) ·
[PriorityBase](PriorityBase/README.md)

## Verification boundary

New Lean work checks require an explicitly assigned native E-worker through
[CI_WORKFLOW.md](CI_WORKFLOW.md). A work pass, theorem audit, final
certification, database admission, and publication are distinct states.
