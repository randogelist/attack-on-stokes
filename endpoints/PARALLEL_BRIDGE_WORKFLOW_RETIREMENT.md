# Parallel bridge workflow retirement register

This is the canonical disposition record for the former `parallel-bridge-workflow` scheduler and stage tree.

## Status

- The 69 stage assignments and all 15 stage plans were reread against their canonical dossiers in `endpoints/subspines/`.
- Completed files receive top and bottom `WORKED_THROUGH` markers and the `_done` suffix before their containing folder is eligible for deletion.
- Stages 2–15 were deleted only after all 70 child files were confirmed `_done`.
- The live MMSM target is `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`; the former scheduler is not a proof or execution route.

## D1 cleanup completed so far

Completed generated/historical records are:

```text
status_done.json
packet_done.json
packet_done.md
H0108Audit_done.lean
check-contract-bridges_done.py
h0108-local-audit_done.txt
h0108-revision-comparison_done.txt
finite-front-lean-receipt_done.txt
combined-lean-receipt_done.txt
```

The first unique source migration is complete:

```text
TimeTrace.lean
  → LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1TimeTrace.lean

time-trace.md
  → Spine/bridges/D1TimeTrace.md
```

The stale copies are now `TimeTrace_done.lean` and `time-trace_done.md`, with top and bottom markers. The theorem name `D1Transfer.eqOn_closed_prefix_of_ae_eq` is preserved. The canonical note records that scalar probe equality still needs representative selection, a separating family, and native-contract assembly.

## D1 semantic cutoffs

| Route | Current endpoint | Open endpoint |
| --- | --- | --- |
| Planar whole-space | Weak velocity/stress, local strong convergence, and distributional Laplacian control | Native global classical velocity-pressure pair, smoothness, pressure regularity, and all compact-window Fourier moments; no `AllDimensions.NSE_A 2 ν` yet |
| Three-dimensional literal-to-dimensional contract | Reconstruction under supplied compact Fourier-moment or Bessel-weighted hypotheses | Native derivation of those moment hypotheses from the literal H0108 witness |
| Physical obstruction transfer | Finite endpoint forces divergence of a fixed localized vorticity-test deficit | A bound or other contradiction excluding the endpoint |
| Time trace | Canonical scalar almost-everywhere-to-every-time theorem | Assembly over spatial probes to equality of selected velocity representatives and the full native contract |
| General-dimensional comparison | Conditional compactness, pressure, uniqueness, smooth-prefix, and Serrin-continuation arguments | Uniform comparison estimates and native assembly for either physical transfer direction |

`PlanarPeriodicRestart.lean` reaches `planar_NSE_B`.

## Remaining deletion condition

The workflow root and `stage_1` remain because the D1 directory still contains unique unworked Lean modules and human-authored notes. Every remaining file must be fully reread, migrated or explicitly retired, marked at both boundaries, and renamed `_done` before the old directory can be removed.

## Evidence boundary

This retirement work is static source organization. It does not execute Lean or Lake, perform a kernel audit, submit a native-worker request, promote historical evidence, certify MMSM, admit a result to a database, or publish a binary.
