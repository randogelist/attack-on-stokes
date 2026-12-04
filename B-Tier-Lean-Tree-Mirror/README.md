# B-Tier-Lean-Tree-Mirror

Canonical B-Tier tree for the final goal

\[
\forall d\ge2,\quad \Omega\in\{\mathbb T^d,\mathbb R^d\},\quad
\forall \nu>0:\qquad
A_\infty\subseteq\operatorname{Reg}_\infty,
\quad \mu_{d,\Omega}(A_\infty)=1.
\]

The repository previously carried this logic in several parallel roots.  They
are now incorporated below this folder so that the MMSM goal has one tree.

## Canonical Lean chain

```text
BTierLeanTreeMirror/MMSM/Core.lean
    model + fixed-law frontier + common null-gap lemma
        ↓
BTierLeanTreeMirror/MMSM/Windows.lean
    finite sections + all-window mass + window route
        ↘
BTierLeanTreeMirror/MMSM/Actions.lean
    physical failure nullity + regular-trace lift
        ↙
BTierLeanTreeMirror/MMSM/Frontier.lean
    route choice for every (d, domain, viscosity)
    + two null exceptional sets
```

Single import:

```lean
import BTierLeanTreeMirror
```

The abstract planning contracts remain in `Core.lean`, `Native.lean`,
`Routes.lean`, and `Assembly.lean`.  The `MMSM` subtree is the manually merged
measure-theoretic E0--E6 implementation.

## Incorporated source trees

| New location | Former root | Role |
|---|---|---|
| `Derivations/NativeRepresentation` | `B-Tier-Major` | M4 → M3 → M1/M2, geometry, M7/M8 and forced derivations |
| `Sources/DeterministicSupply` | `B-Tier-Mejor` | QFB, Fourierman, domain transfer and Measureman supplies |
| `Sources/SelectedTorus3` | `B-Tier-Major-Major` | selected T3 law, witnesses, windows, action and first cell |
| `History/AllDimensionsOriginal` | `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS` | exact pre-merge E0--E6 source for provenance |

The old top-level roots are retired by the consolidation commit.  Their exact
contents remain reachable here and in Git history.

## Canonical dependency policy

The load-bearing native order is

```text
M4 ambient Stokes graph
  → M3 exact ordinary readout
  → M1/M2 representation of the already-regular domain
  → compatible selected global representation
  → window route OR action route
  → per-cell frontier
  → all-dimensional assembly
```

M5/M6 remain the geometric rib.  M7/M8, DU/EH, domain transfer, changing-law
Measureman, M9/M10 and M11 remain visible but lateral unless a concrete cell
explicitly uses them.

## Status boundary

This consolidation is source preparation and static organization.  It does
not claim that every analytical cell is discharged.  No assistant-local Lean,
Lake or kernel audit was performed.  A future work pass requires an explicitly
assigned native E-worker and remains distinct from final certification.
