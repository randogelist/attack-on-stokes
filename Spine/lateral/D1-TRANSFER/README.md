# D1-TRANSFER lateral research package

This is the stable home for the unique source and mathematical notes formerly nested inside `parallel-bridge-workflow/stage_1/D1-TRANSFER/`.

## Classification

D1-TRANSFER is a **lateral domain/dimension comparison route**, not a load-bearing dependency of the MMSM Frontier assembly. The live MMSM spine remains in `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`.

The Lean files are kept in one flat directory so their historical flat imports remain legible. This directory is a source-retention package, not a new verification claim or a promise that the files currently build as one Lake target.

## Source groups

- Low dimensions: `LowDimTransfer.lean`.
- Three-dimensional native/literal contracts: `EuclideanContract3D.lean`, `PeriodicContract3D.lean`, and `H0108DimensionalBridge.lean`.
- Finite fronts and comparison obstructions: `FiniteFrontTransfer.lean`, `LocalizedDatum.lean`, `NonlinearComparison.lean`, `VorticityComparison.lean`, and `WeakMomentum.lean`.
- Fourier-moment machinery: `FourierMomentBounds.lean`.
- Periodic planar closure: `PlanarEnstrophy.lean` and `PlanarPeriodicRestart.lean`.
- Whole-plane approximation: the remaining `Planar*.lean` modules.

The reusable scalar time-trace theorem was promoted separately to:

```text
LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1TimeTrace.lean
```

with its interface note at `Spine/bridges/D1TimeTrace.md`.

## Mathematical notes

- [Dimension two](dimension-two.md)
- [Dimension-three contract comparison](dimension-three-contracts.md)
- [Energy-scaling obstruction](energy-scaling.md)
- [Expanding periodic boxes](expanding-periodic-boxes.md)
- [Localized pressure](local-pressure.md)
- [Localized initial window](localized-initial-window.md)
- [Per-cube uniqueness](per-cube-uniqueness.md)
- [Periodic-limit identification](periodic-limit.md)
- [Serrin continuation](serrin-continuation.md)
- [Smooth-prefix comparison](smooth-prefix.md)
- [Unit-torus scaling](unit-torus-scaling.md)

## Current endpoints

- `PlanarPeriodicRestart.lean` reaches `planar_NSE_B` for the periodic two-dimensional route.
- The whole-plane construction reaches weak velocity/stress, local strong convergence, and distributional Laplacian control, but not a native classical pair satisfying every Fourier-moment requirement.
- The three-dimensional reverse Euclidean contract still needs the compact-window moment upgrade.
- The physical domain-transfer implications remain open.
- The finite-endpoint vorticity argument still needs a bound on its comparison deficit.

## Evidence boundary

The sources were moved without modification by reusing their existing Git objects, except for this index and the updated dimension-three note. No Lean, Lake, kernel audit, native-worker execution, evidence promotion, final certification, database admission, or binary publication was performed.
