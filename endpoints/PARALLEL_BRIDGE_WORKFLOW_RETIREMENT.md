# Parallel bridge workflow retirement register

This is the canonical disposition record for the former `parallel-bridge-workflow` scheduler and stage tree.

## Status

- The 69 stage assignments and all 15 stage plans were reread against their canonical dossiers in `endpoints/subspines/`.
- Completed assignment and plan files received top and bottom `WORKED_THROUGH` markers and the `_done` filename suffix before any containing directory was removed.
- The scheduler is historical static-preparation infrastructure. It is not a Lean compiler route, proof receipt, final certification route, or current MMSM assembly.
- The live MMSM target is `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`, with endpoint state in `endpoints/MMSM_ENDPOINTS.*`.

## Completed workflow-root files

The standalone workflow files were completely reread, compacted into marked archival records, and renamed:

| Former path | `_done` record | Disposition |
| --- | --- | --- |
| `parallel-bridge-workflow/README.md` | `parallel-bridge-workflow/README_done.md` | Historical operating guide retired; this register is its canonical replacement. |
| `parallel-bridge-workflow/run.py` | `parallel-bridge-workflow/run_done.py` | Historical packet scheduler retired. It depended on the old plan and assignment names and is not an authorized execution route. |
| `parallel-bridge-workflow/cutout_endpoints.py` | `parallel-bridge-workflow/cutout_endpoints_done.py` | Historical endpoint renderer retired. Its generated content remains in `endpoints/subspines/` and `endpoints/SUBSPINE_CUTOUT_ENDPOINTS.*`. |

Other completed root records are `plan_done.json`, `checkpoint_dimensions_done.py`, `checkpoint_table_done.py`, `text_worker_done.py`, and `.gitignore_done`. The reusable dimensional validator was migrated to `endpoints/validate_checkpoint_dimensions.py`.

## Deleted completed stage directories

The direct contents of `stage_2` through `stage_15` were checked again before deletion. Every one of their 70 files already had the `_done` suffix: 56 worked-through assignment records and 14 worked-through stage plans. None of those directories contained a nested source package or an unmarked file.

Accordingly, these fully completed directories were removed from the live tree:

```text
parallel-bridge-workflow/stage_2
parallel-bridge-workflow/stage_3
parallel-bridge-workflow/stage_4
parallel-bridge-workflow/stage_5
parallel-bridge-workflow/stage_6
parallel-bridge-workflow/stage_7
parallel-bridge-workflow/stage_8
parallel-bridge-workflow/stage_9
parallel-bridge-workflow/stage_10
parallel-bridge-workflow/stage_11
parallel-bridge-workflow/stage_12
parallel-bridge-workflow/stage_13
parallel-bridge-workflow/stage_14
parallel-bridge-workflow/stage_15
```

Their mathematical content remains in the canonical dossiers and endpoint registers. Their marked pre-deletion forms remain recoverable from Git history at parent commit `6679cfa3d8cdd3d812e68ce6e26d89fcac9108b1`.

`stage_1` was deliberately retained. Although its assignment and plan files are `_done`, it contains the unresolved nested source package `stage_1/D1-TRANSFER/`, so the recursive folder-deletion condition is not met.

## D1 source-tail and truncation audit

The nested directory

```text
parallel-bridge-workflow/stage_1/D1-TRANSFER/
```

contains unique Lean source, research notes, historical receipts, and generated packet records. It is not retired merely because the enclosing assignment is `_done`.

Static inspection established:

- all 24 Lean files end with complete declarations;
- no Lean file ends inside a term, tactic block, comment, or namespace;
- `H0108Audit.lean` is intentionally a short declaration probe;
- the Python compiler script and JSON records have complete textual endings;
- historical receipts have explicit completion or exit-status lines.

The remaining cutoffs are semantic rather than textual:

| Route | Current endpoint | Open endpoint |
| --- | --- | --- |
| Planar whole-space | Weak velocity/stress, local strong convergence, and distributional Laplacian control | Native global classical velocity-pressure pair, smoothness, pressure regularity, and all compact-window Fourier moments; no `AllDimensions.NSE_A 2 ν` yet |
| Three-dimensional literal-to-dimensional contract | Reconstruction under supplied compact Fourier-moment or Bessel-weighted hypotheses | Native derivation of those moment hypotheses from the literal H0108 witness |
| Physical obstruction transfer | Finite endpoint forces divergence of a fixed localized vorticity-test deficit | A bound or other contradiction excluding the endpoint |
| Time trace | Scalar continuous functions agreeing almost everywhere agree on a closed interval | Assembly over spatial probes to equality of selected velocity representatives and the full native contract |
| General-dimensional comparison | Conditional compactness, pressure, uniqueness, smooth-prefix, and Serrin-continuation arguments | Uniform comparison estimates and native assembly for either physical transfer direction |

`PlanarPeriodicRestart.lean` does reach `planar_NSE_B`; that periodic branch is not truncated at its intended endpoint.

The detailed local disposition remains in `parallel-bridge-workflow/stage_1/D1-TRANSFER/RETENTION.md`.

## Remaining deletion condition

The workflow root and `stage_1` must remain until every file under `stage_1/D1-TRANSFER/` has been fully reread, given top and bottom completion markers, assigned a migrate/retain/retire disposition, and renamed `_done` where appropriate. Unique Lean modules and human-authored notes require a stable destination before their old directory can be removed.

## Evidence boundary

This retirement work is static source organization. It does not execute Lean or Lake, perform a kernel audit, submit a native-worker request, promote historical evidence, certify MMSM, admit a result to a database, or publish a binary.
