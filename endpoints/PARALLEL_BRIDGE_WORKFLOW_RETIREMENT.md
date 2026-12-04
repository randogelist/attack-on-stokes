# Parallel bridge workflow retirement register

This is the canonical disposition record for the former `parallel-bridge-workflow` scheduler and stage tree.

## Status

- The 69 stage assignments and all 15 stage plans were reread against their canonical dossiers in `endpoints/subspines/`.
- Completed files receive top and bottom `WORKED_THROUGH` markers and the `_done` suffix before their containing folder is eligible for deletion.
- The scheduler is historical static-preparation infrastructure. It is not a Lean compiler route, proof receipt, final certification route, or current MMSM assembly.
- The live MMSM target is `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`, with endpoint state in `endpoints/MMSM_ENDPOINTS.*`.

## Completed workflow-root files

The standalone workflow files were completely reread and renamed `_done`: `README`, `run`, `cutout_endpoints`, the plan, both checkpoint scripts, the text-worker adapter, and the workflow ignore file. Reusable dimensional validation was migrated to `endpoints/validate_checkpoint_dimensions.py`. The archived scheduler and renderer are inert.

## Deleted completed stage directories

The contents of `stage_2` through `stage_15` were checked again before deletion. All 70 files had the `_done` suffix: 56 assignment records and 14 stage plans. No deleted stage contained nested source or an unmarked file. Their marked pre-deletion forms remain recoverable from parent commit `6679cfa3d8cdd3d812e68ce6e26d89fcac9108b1`.

`stage_1` remains because it contains the unresolved nested source package `stage_1/D1-TRANSFER/`.

## D1 historical batch completed

Six clearly historical D1 files were fully reread and converted to boundary-marked `_done` records:

| Former path | `_done` record | Disposition |
| --- | --- | --- |
| `status.json` | `status_done.json` | Generated scheduler state; worker verification remained `NOT_RUN`. |
| `H0108Audit.lean` | `H0108Audit_done.lean` | Three-line declaration probe; retained as an inert archival comment. |
| `check-contract-bridges.py` | `check-contract-bridges_done.py` | Former local Lean/hash script; truncated to an inert archival description. |
| `h0108-local-audit.txt` | `h0108-local-audit_done.txt` | Historical declaration readback; no promotion. |
| `h0108-revision-comparison.txt` | `h0108-revision-comparison_done.txt` | Historical revision comparison; no current-source certification inferred. |
| `finite-front-lean-receipt.txt` | `finite-front-lean-receipt_done.txt` | Historical exact-target receipt; existing hashes preserved without recomputation. |

Local note links were updated to the renamed historical records. The exact former sources remain in Git history.

## D1 semantic cutoffs

The remaining source cutoffs are mathematical rather than textual:

| Route | Current endpoint | Open endpoint |
| --- | --- | --- |
| Planar whole-space | Weak velocity/stress, local strong convergence, and distributional Laplacian control | Native global classical velocity-pressure pair, smoothness, pressure regularity, and all compact-window Fourier moments; no `AllDimensions.NSE_A 2 ν` yet |
| Three-dimensional literal-to-dimensional contract | Reconstruction under supplied compact Fourier-moment or Bessel-weighted hypotheses | Native derivation of those moment hypotheses from the literal H0108 witness |
| Physical obstruction transfer | Finite endpoint forces divergence of a fixed localized vorticity-test deficit | A bound or other contradiction excluding the endpoint |
| Time trace | Scalar continuous functions agreeing almost everywhere agree on a closed interval | Assembly over spatial probes to equality of selected velocity representatives and the full native contract |
| General-dimensional comparison | Conditional compactness, pressure, uniqueness, smooth-prefix, and Serrin-continuation arguments | Uniform comparison estimates and native assembly for either physical transfer direction |

`PlanarPeriodicRestart.lean` reaches `planar_NSE_B`; that periodic branch is not truncated at its intended endpoint. Detailed local dispositions remain in `parallel-bridge-workflow/stage_1/D1-TRANSFER/RETENTION.md`.

## Remaining deletion condition

The workflow root and `stage_1` must remain until every remaining D1 file has been fully reread, marked at both boundaries, assigned a migrate/retain/retire disposition, and renamed `_done`. Unique Lean modules and human-authored notes require a stable destination before their old directory can be removed.

## Evidence boundary

This retirement work is static source organization. It does not execute Lean or Lake, perform a kernel audit, submit a native-worker request, promote historical evidence, certify MMSM, admit a result to a database, or publish a binary.
