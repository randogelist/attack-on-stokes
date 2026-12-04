# Next construction batch

## Active mesoscopic target

```text
DIMENSIONAL_REGULAR_DOMAIN_REPRESENTATION_FOUNDATION
```

The first batch builds definitions and exact theorem signatures only for the unconditional common substrate. It does not attempt M7, M8, fixed-law coverage, or cross-domain transfer.

## Current progress

The static theorem contracts for U00–U04 are now frozen in
[`05_Static_Theorem_Contracts`](05_Static_Theorem_Contracts/README.md).
They identify exact native scopes, existing anchors, proposed declaration
shapes, module locations and non-conclusions.

Current evidence state:

```text
U00–U04: STATIC-CONTRACT
Lean source: not yet claimed PREPARED
Remote compiler: not invoked
```

The next implementation step is **A1**, followed by A2/A3.  No later batch
should introduce a competing native context.

## Batch A · Native contexts and Fourier cores

### A1 · Context record

Proposed module:

```text
Spine/Dimensional/NativeContext.lean
```

Contract:

```text
05_Static_Theorem_Contracts/U00_NATIVE_CONTEXT.md
```

Define or collect the parameters and interfaces for dimension, domain, viscosity, horizon, data core, Fourier convention, pressure gauge, solutions and restriction. Reuse `ModifiedNSE.Periodic` and `ModifiedNSE.Euclidean` records rather than redefining the physical equation.

### A2 · Periodic Fourier core

Proposed module:

```text
Spine/Dimensional/PeriodicSmoothCore.lean
```

Target declaration:

```text
DIMENSIONAL_PERIODIC_SMOOTH_SOLENOIDAL_FOURIER_CORE
```

Contract:

```text
05_Static_Theorem_Contracts/U01_FOURIER_CORES.md
```

### A3 · Euclidean Fourier core

Proposed modules:

```text
Spine/Dimensional/EuclideanSmoothCore.lean
Spine/Dimensional/DataScopeComparison.lean
```

Targets:

```text
DIMENSIONAL_EUCLIDEAN_SCHWARTZ_SOLENOIDAL_FOURIER_CORE
DIMENSIONAL_SCHWARTZ_TO_HINF_SIGMA_DENSE
```

### A4 · Scope-comparison register

Create a source-level table recording which theorem uses Schwartz, `H∞∩L²`, or energy data. The register must be imported or referenced by later root manifests, so scope changes cannot occur silently.

## Batch B · Maximal fronts and cutoff references

Contracts:

```text
05_Static_Theorem_Contracts/U03_MAXIMAL_FRONTS.md
05_Static_Theorem_Contracts/U04_CUTOFF_REFERENCES.md
```

Proposed modules:

```text
Spine/Dimensional/PeriodicMaximalClassicalFront.lean
Spine/Dimensional/EuclideanMaximalClassicalFront.lean
Spine/Dimensional/TwoDimensionalGlobalRegularity.lean
Spine/Dimensional/MaximalClassicalFront.lean
Spine/Dimensional/PeriodicCutoffReference.lean
Spine/Dimensional/EuclideanCutoffReference.lean
Spine/Dimensional/CutoffAction.lean
```

Targets:

```text
DIMENSIONAL_PERIODIC_SMOOTH_MAXIMAL_CLASSICAL_FRONT
DIMENSIONAL_EUCLIDEAN_SMOOTH_MAXIMAL_CLASSICAL_FRONT
DIMENSIONAL_PERIODIC_TWO_DIMENSIONAL_GLOBAL_REGULARITY
DIMENSIONAL_EUCLIDEAN_TWO_DIMENSIONAL_GLOBAL_REGULARITY
DIMENSIONAL_PERIODIC_GLOBAL_CUTOFF_REFERENCE
DIMENSIONAL_EUCLIDEAN_GLOBAL_CUTOFF_REFERENCE
```

The Euclidean cutoff theorem must not use a finite-dimensional ODE description.

## Batch C · Critical estimates

Proposed modules:

```text
Spine/Dimensional/CriticalProduct.lean
Spine/Dimensional/LinearizedStokesResponse.lean
Spine/Dimensional/CutoffResidual.lean
```

Targets:

```text
DIMENSIONAL_CRITICAL_PRODUCT
DIMENSIONAL_LINEARIZED_STOKES_RESPONSE
DIMENSIONAL_CUTOFF_RESIDUAL_SUPPRESSION
```

Split torus and whole-space proofs where low frequencies differ; expose a common theorem only after both specializations exist.

## Batch D · Action characterization

Proposed modules:

```text
Spine/Dimensional/FouriermanAction.lean
Spine/Dimensional/FouriermanSections.lean
```

Targets:

```text
DIMENSIONAL_FOURIERMAN_ACTION_DICHOTOMY
DIMENSIONAL_FOURIERMAN_SECTIONS
```

Acceptance requires a precise statement of the strongest proved equivalence with `D_T`.

## Batch E · GGH representation of `D_T`

Proposed modules:

```text
Spine/Dimensional/GGHSectionedRepresentation.lean
Spine/Dimensional/GGHHorizonCompatibility.lean
```

Targets:

```text
DIMENSIONAL_GGH_SECTIONED_ISOMORPHISM
DIMENSIONAL_GGH_HORIZON_COMPATIBILITY
```

The conclusion is restricted to already regular data. Exact readout for every smooth datum is not part of this batch.

## First dimension to instantiate

Instantiate `d=2` on `T²` and `R²` first. This tests all interfaces against an independently known global theory. Then instantiate `T³`, preserving the historical normalization, before `R³`, `d=4`, and `d≥5`.

## Static preparation acceptance

A candidate is ready for remote submission when:

- imports are explicit;
- no undeclared theorem placeholders are hidden in definitions;
- the exact target theorem name and hypotheses are frozen;
- existing anchors are used only at their registered scope;
- no local Lean/Lake/kernel execution has occurred;
- the assigned worker, target and source revision are specified by the user/workflow.

## Evidence boundary

A static contract is reported as `STATIC-CONTRACT`. Prepared Lean source is reported as `PREPARED`, never `!=!`. The latter requires matching remote diagnostics and the evidence scope required by the project.
