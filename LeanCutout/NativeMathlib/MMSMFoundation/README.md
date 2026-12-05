# Unified MMSM Mathlib foundation

**Full receiver: partial static source staging; uncompiled. Core producer: closed recorded Mathlib header graph; prepared, uncompiled.** The unified canonical `Mathlib.*` source namespace combines the previously separate N04/N05/N06 stages without changing their original files or the live callers. Duplicate paths have identical existing Git blob identifiers and matching recorded Mathlib edges. See `MANIFEST.json` and `provenance/` for reachable roots, source origins and the unresolved frontier. New upstream files are fetched at the exact Mathlib revision and retain copyright and Apache 2.0 notices. Their staged Git blob identifiers were compared with the upstream identifiers returned by the source reads.

## Closed core producer

Package `LeanCutout/NativeMathlib/MMSMFoundation`, native target `+MMSMFoundationCore:leanArts`. `COMPILER_SCOPE.json` records the eight selected roots and exact module count. The Lake library globs contain only that closed union. The locked eight non-Mathlib dependencies are copied from the Nativizer04Measure lock. The configuration is not compiler-validated. Compile only on an explicitly assigned native E worker, retain outputs on E, and establish compatible reuse before downstream integration. The ordinary scheduler's broad `lean-only` cache basis is not evidence that local Mathlib variants are interchangeable.

## Full receiver (not a Lake target yet)

The `BTierLeanTreeMirror/` receiver copies the live Common, Window and Action modules and their N02/N05 helpers from the recorded source base. `MMSMFoundation.lean` is their shared receiving entrypoint. The full import graph still has unresolved edges; this entrypoint is intentionally not an enabled Lake target. PrefixTightness, CappedTightness (Bochner integration and umbrella tactics), and the complete Frontier are not covered. Do not mix this provider with the external Mathlib provider or switch live imports before closure, isolated caller validation and compatible cache readback. No compiler request, cache change, verified replacement or evidence promotion is made by this source staging.
