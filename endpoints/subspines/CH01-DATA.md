# CH01-DATA · Import the periodic three-dimensional critical solution

**B-Tier status.** Derived on the registered inputs.

**Target.** Expose the single SmallH12 solution and the precise trace, derivative, dissipation and projected equation needed for the periodic GGH adapter.

**Hypotheses.** At ν>0 take a real mean-zero solenoidal T³ datum with C_NL‖a‖Ḣ^(1/2)<ν, in the source normalization.

### S1

**One global source witness carries the initial trace, physical equation and Leray–Hopf claims.**

At μ=‖a‖Ḣ¹ᐟ² and δ=ν−C_NL μ>0, apply NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL to its real, solenoidal, mean-zero CriticalSobolev 1 datum. Unpack the same U from the existential. U.critical is continuous on [0,∞) with U.critical(0)=a, positive-time coefficients agree with the physical flow, and U supplies the unforced smooth velocity/pressure for t>0 and the claimed Leray–Hopf uniqueness.

### S2

**The global source budgets bound each finite restriction of the same state and derivative.**

The source indices 3 and −1 mean orders 3/2 and −1/2. Restrict its two L²(0,∞) witnesses to (0,T): the squared norms integrate to at most BD=μ²/(2δ) and B∂=(ν+C_tr μ)²μ²/(2δ), respectively. The same witness also has physical L⁴(0,∞;L⁶) control. This last assertion is a separate source conclusion.

Uses [S1](#s1).

### S3

**The trace and projected equation can be read in homogeneous periodic coordinates.**

On k≠0 the source frequency weight is 2π|k|, and the zero Fourier coefficient vanishes. Against a finite Fourier test compactly supported in (0,T), differentiate the positive-time smooth coefficient, integrate by parts in time, and project away the pressure parallel to k. The derivative budget and density extend the weak derivative to Ḣ⁻¹ᐟ². Strong convergence of U.critical(t) gives the boundary trace at zero without taking a derivative there.

Uses [S2](#s2).

**Scope of the conclusion.** Source-level extraction on unit T³. Identifying the concrete typed coefficient maps, Bochner derivative, zero mode and norm with the consuming graph remains native work. This extraction supplies the input to strict admission.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/CH01-DATA.txt) · [NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean#L18)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean#L18) · [selector PR06](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/CompilePackets/PlannedRoots/endpoints/PR06/Check.lean) (theorem). Single global unit-T³ critical solution with both squared-integral budgets, Leray–Hopf uniqueness, positive-time physical smoothness and L⁴_tL⁶_x at the original strict viscosity radius.
- [`CriticalRegularSolution`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalRegularityContracts.lean#L18) (structure). Source record fixes a continuous critical state from time zero, exact initial value, agreement of positive-time coefficients and the critical bound.
- [`criticalDissipationBudget`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalUniformBounds.lean#L37) (def). Defines the H³ᐟ² squared-integral budget μ²/[2(ν−C_NL μ)].
- [`criticalTimeDerivativeBudget`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalUniformBounds.lean#L40) (def). Defines the H⁻¹ᐟ² derivative budget (ν+C_tr μ)²μ²/[2(ν−C_NL μ)].
- [`CriticalPositiveSobolevFlow.threeHalfState_physical_coeff`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGlobalEnergyClass.lean#L117) (theorem). Identifies the H³ᐟ² source state at t>0 with the cube Fourier coefficients of the physical velocity.
- [`CriticalPositiveSobolevFlow.negativeHalfDerivative_coeff`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGlobalEnergyClass.lean#L124) (theorem). Identifies the negative-half derivative coefficients with those of the actual positive-time physical velocity derivative.
- [`criticalFrequencyWeight_sq_of_ne_zero`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L50) (theorem). Square of the source frequency weight equals the physical Laplacian eigenvalue on nonzero modes.
- [`CriticalPositiveSobolevFlow.physical_equation`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean#L80) (theorem). The pressure-form positive-time unforced momentum equation for the very same periodic source velocity.

1. [S1](#s1). *Cutout input:* `SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL`, `CriticalRegularSolution`. Instantiate the source at ν>0 and the real solenoidal zero-mean datum with δ=ν−C_NL‖a‖>0. Unpack a single U from the existential and its bundled strong trace, positive-time equation and uniqueness fields.

2. [S2](#s2). *Cutout input:* `SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL`, `criticalDissipationBudget`, `criticalTimeDerivativeBudget`. Restrict both nonnegative time integrals on (0,∞) to (0,T), retaining the numerical budgets and the same velocity. The separate Serrin L⁴_tL⁶_x conclusion is another component of the root.

3. [S3](#s3). *Cutout input:* `CriticalPositiveSobolevFlow.threeHalfState_physical_coeff`, `CriticalPositiveSobolevFlow.negativeHalfDerivative_coeff`, `criticalFrequencyWeight_sq_of_ne_zero`, `CriticalPositiveSobolevFlow.physical_equation`, `CriticalRegularSolution`. For each finite Fourier test compactly supported in positive times, the physical coefficient identities give the distributional time derivative by integration by parts. Apply the Leray projection to the physical equation. Extend the test by density using S2; take the initial trace from continuity.

**Target identity.** δ=ν−C_NL μ>0, U(0)=a, ∫‖U‖²Ḣ³ᐟ²≤μ²/(2δ), ∫‖Uₜ‖²Ḣ⁻¹ᐟ²≤(ν+C_tr μ)²μ²/(2δ), μ=‖a‖Ḣ¹ᐟ².

**Closure.** Both budgets and the strong trace are supplied for one physical periodic 3D solution. The consumer still needs its Bochner/graph identification to use this extraction as a GGH input.

### Lean formalization plan

[Lean source for `Spine.Bridges.CH01_DATA`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/CH01_DATA.lean) · conclusion `AttackOnStokes.Bridges.CH01_DATA.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) One global source witness carries the initial trace, physical equation and Leray–Hopf claims. | — |
| `step2` | [S2](#s2) The global source budgets bound each finite restriction of the same state and derivative. | [S1](#s1) |
| `step3` | [S3](#s3) The trace and projected equation can be read in homogeneous periodic coordinates. | [S2](#s2) |
<!-- end: local Lean endpoint chain -->
