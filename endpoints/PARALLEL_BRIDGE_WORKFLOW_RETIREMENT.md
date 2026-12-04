# Parallel bridge workflow retirement register

This is the canonical disposition record for the former `parallel-bridge-workflow` scheduler and stage tree.

## Status

- The 69 stage assignments and all 15 stage plans were reread against their canonical dossiers in `endpoints/subspines/`.
- Completed assignment and plan files carry top and bottom `WORKED_THROUGH` markers and the `_done` filename suffix.
- The scheduler is historical static-preparation infrastructure. It is not a Lean compiler route, proof receipt, final certification route, or current MMSM assembly.
- The live MMSM target is `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`, with endpoint state in `endpoints/MMSM_ENDPOINTS.*`.

## Root files completed

The remaining unmarked root files were completely reread, compacted into archival records, and renamed:

| Former path | `_done` record | Disposition |
| --- | --- | --- |
| `parallel-bridge-workflow/README.md` | `parallel-bridge-workflow/README_done.md` | Historical operating guide retired; this register is its canonical replacement. |
| `parallel-bridge-workflow/run.py` | `parallel-bridge-workflow/run_done.py` | Historical packet scheduler retired. It depended on the old plan and assignment names and is not an authorized execution route. |
| `parallel-bridge-workflow/cutout_endpoints.py` | `parallel-bridge-workflow/cutout_endpoints_done.py` | Historical endpoint renderer retired. Its generated content remains in `endpoints/subspines/` and `endpoints/SUBSPINE_CUTOUT_ENDPOINTS.*`. |

Each archival record names the exact original blob and parent commit. The full former sources therefore remain recoverable from Git history while the live tree no longer presents them as active tools.

Already completed root records include:

- `plan_done.json`;
- `checkpoint_dimensions_done.py`, whose reusable validation logic was migrated to `endpoints/validate_checkpoint_dimensions.py`;
- `checkpoint_table_done.py`;
- `text_worker_done.py`;
- `.gitignore_done`.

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

## Remaining deletion blocker

The workflow root must not be deleted until every file under `stage_1/D1-TRANSFER/` has been reread, given top and bottom markers, assigned a migrate/retain/retire disposition, and renamed `_done` where appropriate. Unique Lean modules and human-authored notes require a stable destination before their old directory can be removed.

## Evidence boundary

This retirement work is static source organization. It does not execute Lean or Lake, perform a kernel audit, submit a native-worker request, promote historical evidence, certify MMSM, admit a result to a database, or publish a binary.
