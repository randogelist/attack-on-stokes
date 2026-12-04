# Parallel bridge workflow retirement register

This file is the canonical disposition record for the former `parallel-bridge-workflow` scheduler and stage tree.

## Status

- The 69 stage assignments and all 15 stage plans were reread against their canonical dossiers in `endpoints/subspines/`.
- Completed assignment files carry top and bottom `WORKED_THROUGH` markers and the `_done` filename suffix.
- The stage scheduler is historical static-preparation infrastructure. It is not a Lean compiler route, proof receipt, final certification route, or current MMSM assembly.
- The live MMSM target is `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean` with canonical endpoint state in `endpoints/MMSM_ENDPOINTS.*`.

## Disposition of the workflow engine

| Former component | Disposition |
| --- | --- |
| `plan.json` | Historical 69-job schedule. Retired after all assignment rows were worked through. |
| `run.py` | Historical packet generator and optional local text-worker dispatcher. Retire after complete source reread. |
| `text_worker.py` | Historical stdin/stdout adapter for a user-selected text worker. Retired. |
| `cutout_endpoints.py` | Historical renderer for dossier endpoint-chain sections. Its generated mathematical content remains in `endpoints/subspines/` and `endpoints/SUBSPINE_CUTOUT_ENDPOINTS.*`. |
| `checkpoint_table.py` | Obsolete root-README table updater. The current root README has no old checkpoint table markers. Retired. |
| `checkpoint_dimensions.py` | Reusable static validator. Migrated to `endpoints/validate_checkpoint_dimensions.py`; the original workflow copy is retired. |
| `.gitignore` | Only ignored the generated `workspace/` and `__pycache__/` directories. Retired with the scheduler. |
| `README.md` | Historical operating guide. Keep until its remaining inbound references are redirected, then mark `_done`. |

## Remaining deletion blockers

The workflow root must not be deleted until every file is marked `_done`. The principal remaining blocker is:

```text
parallel-bridge-workflow/stage_1/D1-TRANSFER/
```

That directory contains source, research notes, receipts, and generated packets rather than assignment sheets. Each file must be reread and given an explicit disposition before the directory can be retired.

The large historical sources `run.py` and `cutout_endpoints.py`, plus the root `README.md`, also remain pending their own final marker/rename pass.

## Evidence boundary

This retirement work is static source organization. It does not execute Lean or Lake, perform a kernel audit, submit a native worker request, promote historical evidence, or certify MMSM.
