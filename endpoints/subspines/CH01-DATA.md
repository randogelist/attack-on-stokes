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
