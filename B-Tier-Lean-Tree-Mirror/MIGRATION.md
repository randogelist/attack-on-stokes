# Consolidation migration

This file records the physical move performed after the logical mirror was
accepted as the canonical B-Tier goal tree.

## Path replacements

```text
B-Tier-Major/
  -> B-Tier-Lean-Tree-Mirror/Derivations/NativeRepresentation/

B-Tier-Mejor/
  -> B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/

B-Tier-Major-Major/
  -> B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/

MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/
  -> BTierLeanTreeMirror/MMSM/          canonical merged logic
  -> History/AllDimensionsOriginal/     exact pre-merge source
```

The first three moves preserve exact source blobs.  The fourth is a manual
merge: repeated endpoint wrappers and dependency layers are replaced by four
canonical modules.  The exact old tree remains read-only in `History` so no
mathematical or provenance material is lost.

## Import direction

New structural work should import:

```lean
import BTierLeanTreeMirror
```

or the focused entry point:

```lean
import BTierLeanTreeMirror.MMSM
```

Historical source modules are not automatically promoted into the canonical
closure.  They remain supplies whose exact hypotheses must be wired into a
cell before the frontier theorem applies.

## Verification boundary

The move is a Git source transformation and static inspection only.  It has
not been compiled in the assistant workspace.  Matching E-worker compilation
and theorem-level evidence remain separate future operations.
