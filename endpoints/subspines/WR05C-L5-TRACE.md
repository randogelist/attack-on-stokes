# WR05C-L5-TRACE · Strong trace for the native Hilbert triple

**B-Tier status.** Derived on the registered inputs.

**Target.** Every trajectory with u in L²H^(s+1) and weak u′ in L²H^(s−1) has a unique C([0,T];H^s) representative, for either concrete realization of the scale.

**Hypotheses.** Use the common spectral triple with m≥1 and ν,T>0. The input trajectory and derivative are given without a PDE solution.

**Bridge inputs.** `WR05C-L1`.

### S1

**Each bounded spectral cutoff of an intersection trajectory has an absolutely continuous H^s representative.**

For u∈L²H^(s+1) with weak u′∈L²H^(s−1), P_Ru has weak derivative P_Ru′. On the bounded band all three norms are equivalent. After subtracting the Bochner primitive of P_Ru′, each scalar pairing has zero distributional derivative and is constant. A countable dense family of pairings identifies one constant vector.

### S2

**The band estimates control the entire closed time interval.**

For z=(P_R−P_S)u one has d‖z‖_s²/dt=2 Re⟨z′,mz⟩_(s−1). Integrate between t and any base time, average that time over [0,T], and apply Cauchy–Schwarz to obtain sup_t‖z(t)‖_s²≤T⁻¹‖z‖²_(L²H^s)+2‖z′‖_(L²H^(s−1))‖z‖_(L²H^(s+1)).

Uses [S1](#s1).

### S3

**The limit is the unique continuous representative and evaluation is bounded.**

The right side tends to zero by weighted spectral tail convergence and m≥1. Uniform limits of P_Ru give a continuous H^s-valued curve. Convergence also in L²H^s identifies it with u a.e. Two continuous representatives agreeing a.e. agree everywhere. The same bound with a single cutoff and passage to the limit bounds endpoint evaluation.

Uses [S2](#s2).

**Scope of the conclusion.** This constructs traces for arbitrary intersection trajectories before a Stokes equation or inverse has been imposed. The factor T⁻¹ requires T>0.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_2/WR05C-L5-TRACE.txt) · [integral_comp_comm](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L69) · [tendsto_integral_of_dominated_convergence](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L57)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`criticalTracePrimitive_absolutelyContinuous`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean#L52) (theorem). The real and imaginary parts of the 3D periodic coordinate primitive of an L²H^(−1/2) derivative are absolutely continuous.
- [`CRITICAL_FINITE_FOURIER_BAND_TRACE_BOUND`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalTraceBand.lean#L137) (theorem). For periodic 3D critical finite bands, the supremum of H^(1/2) energy is bounded by the time average plus the L² derivative and higher-order norm product.
- [`CRITICAL_HHALF_STRONG_TRACE`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalTraceStrong.lean#L103) (theorem). Given compatible critical coefficient evolution, L² upper/lower norms and initial coefficients in 3D, constructs a continuous H^(1/2) representative with that exact trace.
- [`criticalSobolevCutoff_tendsto`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean#L123) (theorem). The 3D periodic Sobolev cutoffs converge strongly at every integer-encoded order q/2.

1. [S1](#s1). *Cutout input:* `criticalTracePrimitive_absolutelyContinuous`. The periodic critical primitive gives absolute continuity coordinatewise. On an arbitrary bounded band, identify the Hilbert-valued weak derivative with its Bochner primitive by scalar testing on a countable dense set.

2. [S2](#s2). *Cutout input:* `CRITICAL_FINITE_FOURIER_BAND_TRACE_BOUND`. The source has the exact average-plus-product estimate at the 3D critical order. The general-band calculation differentiates ‖z‖_s² with cross term 2Re⟨z′,mz⟩_(s−1) and averages the initial comparison time.

3. [S3](#s3). *Cutout input:* `CRITICAL_HHALF_STRONG_TRACE`, `criticalSobolevCutoff_tendsto`. Periodic H^(1/2) trace is realized from the stated coefficient evolution, with strong cutoff approximation. In arbitrary d, apply the preceding estimate to tail differences, then identify the uniform limit a.e. with the native trajectory.

**Target identity.** sup_t‖z(t)‖_s² ≤ T⁻¹‖z‖²_(L²H^s)+2‖z′‖_(L²H^(s−1))‖z‖_(L²H^(s+1)).

**Closure.** Existence and uniqueness of the strong H^s trace for the native weak-derivative intersection precede solving Stokes. The imported strong trace is periodic 3D and takes a compatible coefficient evolution as input.

### Lean formalization plan

[Lean source for `Spine.Bridges.WR05C_L5_TRACE`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/WR05C_L5_TRACE.lean) · conclusion `AttackOnStokes.Bridges.WR05C_L5_TRACE.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) Each bounded spectral cutoff of an intersection trajectory has an absolutely continuous H^s representative. | — |
| `step2` | [S2](#s2) The band estimates control the entire closed time interval. | [S1](#s1) |
| `step3` | [S3](#s3) The limit is the unique continuous representative and evaluation is bounded. | [S2](#s2) |
<!-- end: local Lean endpoint chain -->
