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
| `run.py` | Historical packet generator and optional local text-worker dispatcher. Its source tail is complete; retire after marking the full file worked through. |
| `text_worker.py` | Historical stdin/stdout adapter for a user-selected text worker. Retired. |
| `cutout_endpoints.py` | Historical renderer for dossier endpoint-chain sections. Its source tail is complete. Its generated mathematical content remains in `endpoints/subspines/` and `endpoints/SUBSPINE_CUTOUT_ENDPOINTS.*`. |
| `checkpoint_table.py` | Obsolete root-README table updater. The current root README has no old checkpoint table markers. Retired. |
| `checkpoint_dimensions.py` | Reusable static validator. Migrated to `endpoints/validate_checkpoint_dimensions.py`; the original workflow copy is retired. |
| `.gitignore` | Only ignored the generated `workspace/` and `__pycache__/` directories. Retired with the scheduler. |
| `README.md` | Complete historical operating guide, but stale: it still describes an active scheduler and old `PLAN.txt`/`plan.json` names. Keep until its remaining inbound references are redirected, then mark `_done`. |

## D1 source-tail and truncation audit

This audit is a static source read. It does not execute Lean or treat a historical receipt as evidence for the current branch.

### Literal integrity

- All 24 Lean files in `stage_1/D1-TRANSFER/` have complete final declarations and balanced explicit namespace endings where their namespace form requires one. No file ends inside a declaration, tactic block, comment, or namespace.
- `H0108Audit.lean` is intentionally a three-line declaration probe. Its short length is not a truncated proof.
- `check-contract-bridges.py`, `packet.json`, `status.json`, `run.py`, and `cutout_endpoints.py` have complete textual endings.
- `combined-lean-receipt.txt`, `finite-front-lean-receipt.txt`, and `h0108-local-audit.txt` terminate with explicit historical completion or exit-status lines. They are complete historical records, not current work-pass evidence.
- The combined historical compiler script names 21 modules. `FiniteFrontTransfer.lean` has its separate historical receipt, `H0108Audit.lean` has its separate declaration audit, and `TimeTrace.lean` has no compiler receipt in this subtree. That coverage split is an evidence boundary, not text truncation.

### Semantic cutoffs

| Source endpoint | Last established result | Missing endpoint |
| --- | --- | --- |
| `PlanarWeakLimit.lean` and `PlanarLaplacianLimit.lean` | A global whole-plane weak velocity, local strong convergence, a weak stress package, and distributional spatial Laplacian control | A native global classical velocity-pressure pair satisfying `Euclidean.Regular`, including pressure regularity, smoothness, and every compact-window Fourier moment; consequently no `AllDimensions.NSE_A 2 ν` theorem is present |
| `EuclideanContract3D.lean` | Dimensional-to-literal implication and literal-to-dimensional reconstruction under compact Fourier-moment or Bessel-weighted Fourier hypotheses | A native proof deriving those moment hypotheses from the literal H0108 witness; the proposed Sobolev/Tao upgrade remains prose-level |
| `H0108DimensionalBridge.lean` | Conditional obstruction reductions, localized comparison identities, restart inequalities, and divergence of a fixed localized vorticity-test deficit at a finite endpoint | A bound forcing that deficit to stay finite, or another contradiction excluding the endpoint; neither physical domain-transfer implication is assembled |
| `TimeTrace.lean` | Equality everywhere on one closed time interval for two continuous scalar functions that agree almost everywhere | Assembly from scalar spatial probes to equality of the selected velocity representatives and then to the full native solution contract |
| General-dimensional comparison notes | Conditional compactness, pressure-tail, uniqueness, smooth-prefix, and Serrin-continuation arguments | The uniform comparison estimate and native formal assembly needed for either general physical transfer direction |

`PlanarPeriodicRestart.lean` is not semantically truncated at the corresponding periodic endpoint: it reaches `planar_NSE_B`. The asymmetry is confined to the whole-plane construction and the higher-dimensional transfer work.

## Remaining deletion blockers

The workflow root must not be deleted until every file is marked `_done`. The principal remaining blocker is:

```text
parallel-bridge-workflow/stage_1/D1-TRANSFER/
```

That directory contains source, research notes, receipts, and generated packets rather than assignment sheets. Literal source-tail inspection is now complete, but each file still needs an explicit migrate, retain-as-history, or retire disposition. The semantic cutoffs above must be preserved as open obligations rather than mistaken for damaged files.

The large historical sources `run.py` and `cutout_endpoints.py`, plus the root `README.md`, have complete tails but remain pending their final marker/rename pass.

## Evidence boundary

This retirement work is static source organization. It does not execute Lean or Lake, perform a kernel audit, submit a native worker request, promote historical evidence, or certify MMSM.
