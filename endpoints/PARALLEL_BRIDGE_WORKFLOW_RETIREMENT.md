# Parallel bridge workflow retirement register

This is the canonical disposition record for the former `parallel-bridge-workflow` scheduler and stage tree.

## Status

- The 69 stage assignments and all 15 stage plans were reread against their canonical dossiers in `endpoints/subspines/`.
- Completed files receive top and bottom `WORKED_THROUGH` markers and the `_done` suffix before their containing folder is eligible for deletion.
- The scheduler is historical static-preparation infrastructure. It is not a Lean compiler route, proof receipt, final certification route, or current MMSM assembly.
- The live MMSM target is `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`, with endpoint state in `endpoints/MMSM_ENDPOINTS.*`.

## Completed workflow root and stages

The standalone scheduler files were reread and renamed `_done`; reusable dimensional validation was migrated to `endpoints/validate_checkpoint_dimensions.py`. Stages 2–15 were deleted only after all 70 child files were confirmed `_done`. Their marked pre-deletion forms remain recoverable from parent commit `6679cfa3d8cdd3d812e68ce6e26d89fcac9108b1`.

`stage_1` remains because it contains the unresolved nested source package `stage_1/D1-TRANSFER/`.

## Completed D1 historical and generated records

The following D1 paths completed the reread, boundary-marker, and `_done` protocol:

- generated records: `status_done.json`, `packet_done.json`, and `packet_done.md`;
- historical probe/script: `H0108Audit_done.lean` and `check-contract-bridges_done.py`;
- historical exact-scope records: `h0108-local-audit_done.txt`, `h0108-revision-comparison_done.txt`, `finite-front-lean-receipt_done.txt`, and `combined-lean-receipt_done.txt`.

The combined receipt was reread across its entire 327-line body. It records a former Lean 4.33.0 run over 21 D1 modules plus the selected `DimensionInitial` source, historical warnings, theorem axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`, and a final pass signal. It does not verify the current branch or consolidated MMSM source. Existing historical hashes were not recomputed.

## D1 semantic cutoffs

| Route | Current endpoint | Open endpoint |
| --- | --- | --- |
| Planar whole-space | Weak velocity/stress, local strong convergence, and distributional Laplacian control | Native global classical velocity-pressure pair, smoothness, pressure regularity, and all compact-window Fourier moments; no `AllDimensions.NSE_A 2 ν` yet |
| Three-dimensional literal-to-dimensional contract | Reconstruction under supplied compact Fourier-moment or Bessel-weighted hypotheses | Native derivation of those moment hypotheses from the literal H0108 witness |
| Physical obstruction transfer | Finite endpoint forces divergence of a fixed localized vorticity-test deficit | A bound or other contradiction excluding the endpoint |
| Time trace | Scalar continuous functions agreeing almost everywhere agree on a closed interval | Assembly over spatial probes to equality of selected velocity representatives and the full native contract |
| General-dimensional comparison | Conditional compactness, pressure, uniqueness, smooth-prefix, and Serrin-continuation arguments | Uniform comparison estimates and native assembly for either physical transfer direction |

`PlanarPeriodicRestart.lean` reaches `planar_NSE_B`. Detailed local dispositions remain in `parallel-bridge-workflow/stage_1/D1-TRANSFER/RETENTION.md`.

## Remaining deletion condition

The workflow root and `stage_1` must remain until every remaining D1 file has been fully reread, marked at both boundaries, assigned a migrate/retain/retire disposition, and renamed `_done`. Unique Lean modules and human-authored notes require a stable destination before their old directory can be removed.

## Evidence boundary

This retirement work is static source organization. It does not execute Lean or Lake, perform a kernel audit, submit a native-worker request, promote historical evidence, certify MMSM, admit a result to a database, or publish a binary.
