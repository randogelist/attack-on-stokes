# B-Tier-Lean-Tree-Mirror

One live Lean tree for the MMSM goal:

\[
\forall d\ge2,\quad \Omega\in\{\mathbb T^d,\mathbb R^d\},\quad
\forall \nu>0:\qquad
A_\infty\subseteq\operatorname{Reg}_\infty,
\quad \mu_{d,\Omega}(A_\infty)=1.
\]

One centered probability law is fixed for each dimension and domain before
viscosity, horizons, or certificate budgets are varied.

## Live spine

```text
MMSM/Core.lean
  context, selected model, frontier, null-gap lemmas
        ↓
MMSM/Native.lean
  M4 → M3 → M1/M2 → compatible global representation
  M5/M6 attached as geometry
        ↓
        ├── MMSM/Windows.lean
        │     finite sections → all-window mass → null realization gap
        │
        └── MMSM/Actions.lean
              physical failure null → regular-trace gap null
        ↓
MMSM/Frontier.lean
  one route per (dimension, domain, viscosity) → MMSM
```

Single import:

```lean
import BTierLeanTreeMirror
```

The capstone declaration is:

```lean
BTierLeanTreeMirror.MMSM.MMSM_of_routes
```

It requires, for every quantified cell:

1. a native `NativeSpine` supplying exact-readout soundness;
2. measurability of the selected admitted trace image;
3. either a `WindowRoute` or an `ActionRoute` under the same fixed law.

## Simplification

The former planning stack (`Core`, `Native`, `Routes`, `Assembly`) duplicated
the live MMSM modules and has been removed.  Copied source and history trees
have also been removed from the working tree; their exact contents remain in
Git history.  The repository now carries one canonical logical path rather
than a live tree plus internal archives of earlier trees.

M7/M8, DU/EH, domain transfer, changing-law Measureman, and the forced branch
remain lateral research questions.  They are not silently promoted into MMSM
premises.

## Status

This is B-Tier source organization and logical assembly.  It does not discharge
the native PDE or fixed-law probability estimates.  No assistant-local Lean,
Lake, or kernel execution was performed, and no theorem evidence or
certification status is promoted by this tree.
