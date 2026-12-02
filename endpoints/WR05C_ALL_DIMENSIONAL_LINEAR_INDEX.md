# WR05C — all-dimensional linear Stokes realization (round 11)

> **Full Methboke submodule lookup (batch 28).** Remaining Methboke source references resolve to the exact pinned checkout paths recorded in [METHBOKE_SUBMODULES.json](../LeanCutout/METHBOKE_SUBMODULES.json) and the associated machine-readable endpoint index. The primary snapshot is `LeanCutout/MethbokeFull/` at `fb78468d9a9e3b6586b06b3461d485a4127a37e3`; the historical snapshot used for the four older entries is `LeanCutout/MethbokeHistorical/5a44e985c15a302110fd91d064431f1183e55857/`. The original pinned GitHub source URLs remain clickable browser references, since a gitlink is not a regular superproject source directory. No cross-revision equivalence or new proof evidence is asserted.


**B-Tier indexing only.** Additive refinement of M4.1 and M4.5, scoped to finite n≥2, T^n or R^n, inhomogeneous physical Sobolev norms; covers critical s=n/2−1 and the separately frozen safe order. No theorem verification.

Base `b6a429bf78d7830f8a85bad29f22ded654ee6426`; provider observed `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted).

The [M4.1 dimensional assembly](M4_1_DIMENSIONAL_ASSEMBLY.md) gives the unshifted physical coordinate isometry, proves the sharp Euclidean trace bound, and includes a Lean candidate for the finite periodic construction.

## Common low-frequency-safe identity

Set A=−PΔ, W=I+A, v=e^(−νt)u and g=e^(−νt)f. Then v′+νWv=g. With weights (1+λ)^s and λ=4π²|ξ|², the exact shifted identity is

```math
\boxed{\|a\|_{H^s}^2+\nu^{-1}\int_0^t\|g\|_{H^{s-1}}^2=\|v(t)\|_{H^s}^2+\nu^{-1}\int_0^t\|v'\|_{H^{s-1}}^2+\nu\int_0^t\|v\|_{H^{s+1}}^2.}
```

Let G=||a||²+ν⁻¹||f||², M=e^(2νT)G. The bounds for unshifted u are sup||u||²≤M, ν||u||²_L²H^(s+1)≤M and ν⁻¹||u′||²_L²H^(s−1)≤4M. They apply to differences independently of spectral cutoff. The shifted identity is not an unshifted norm identity.

## Native trace without assuming Stokes existence

For bounded-band differences z in the native intersection, prove the energy identity by weak time derivative → AC primitive. The finite-interval estimate is

```math
\boxed{\sup_{0\le t\le T}\|z(t)\|_{H^s}^2\le T^{-1}\|z\|_{L^2H^{s+1}}^2+2\|z'\|_{L^2H^{s-1}}\|z\|_{L^2H^{s+1}}.}
```

Passing to the limit establishes the native trace independently of the Stokes inverse. The actual inverse then identifies the two coordinate spaces.

## Frozen metric boundary

The graph pullback norm is isometric to the viscosity-weighted coordinate sum. It is only equivalent to the original native intersection norm; the frozen GGH safe-order metric and its adjoints/Gram floors must not silently be replaced. No metric-dependent proof promotion.

## Implementation refinement

### WR05C-L1 — Dimension-generic weighted Fourier realization
Set λ=4π²|ξ|² (or integer frequency k), w=1+λ. Define H^r through the isometry c↦w^(r/2)c into L² or ℓ²; retain real conjugacy and transverse constraints, plus torus mean-zero.

- Prove 1+|ξ|²≤w≤4π²(1+|ξ|²), so the physical and Mathlib Bessel norms are equivalent with factor (2π)^|r|; negative r reverses pointwise inequalities. No assertion of equality.
- Construct measurable projection P(ξ)=I−ξ⊗ξ/|ξ|² off zero, choose I at the Euclidean zero (a null point); torus zero removed separately. Prove contraction, self-adjointness, evenness, reality compatibility, and weighted L² action by conjugating with scalar weights. Do not rely on smoothness at zero or the temperate-growth multiplier theorem.
- Identify Fourier transverse condition with distributional divergence in every required order; for negative order use tempered distributions and local integrability on bounded frequency sets, not point evaluation of L² functions.

**Gate:** Actual real closed Hilbert subspaces and calibrated Fourier transform. R3 source is a model, not an n-dimensional proof.

### WR05C-L2 — Bounded spectral band Stokes primitive
For symmetric frequency cut P_R=1_{λ≤R}, A is bounded on its range; use smooth-in-time band-supported data and forcing to solve the linear Stokes equation in this Hilbert subspace.

- P_R commutes with real conjugacy, transverse projection, A, and the weight. On a bounded band all Sobolev norms are equivalent.
- Use operator exponential multiplier e^(−νtλ) and u(t)=e^(−νtA)a+∫₀ᵗ e^(−ν(t−r)A)f(r)dr; establish derivative by bounded operator calculus/Bochner FTC. No pointwise continuous Fourier representative is required.
- For Rn avoid describing P_R as finite rank: the band is infinite-dimensional, but A is bounded there. Periodic finite sums are a special case.

**Gate:** Actual solution and trace on the band; no assumed primitive or hidden maximal-regularity premise.

### WR05C-L3 — Shifted energy identity with uniform low-frequency estimates
For v=e^(−νt)u, g=e^(−νt)f and W=I+A, v′+νWv=g. In physical inhomogeneous H^s norm, expand the forcing square.

- For band-smooth solutions obtain ||a||_s²+ν⁻¹∫₀ᵗ||g||_(s−1)² = ||v(t)||_s²+ν⁻¹∫₀ᵗ||v′||_(s−1)²+ν∫₀ᵗ||v||_(s+1)². Cross term is 2⟨v′,Wv⟩_(s−1)=d||v||_s²/dt.
- Define G=||a||_s²+ν⁻¹||f||²_L²H^(s−1), M=e^(2νT)G. Then sup||u||_s²≤M, ν||u||²_L²H^(s+1)≤M, and ν⁻¹||u′||²_L²H^(s−1)≤4M via u′=e^(νt)v′+νu and H^(s+1)→H^(s−1) contraction.
- Apply the same bounds to differences. Constants depend on ν,T, not the spectral radius, and include all Euclidean low frequencies. The time shift is a proof device, not a modification of physical viscosity or final graph.

**Gate:** Exact shifted identity and unshifted estimates; no equality claim for the original unshifted inhomogeneous energy budget.

### WR05C-L4 — Weighted Bochner completion and native distributional equation
For arbitrary datum a and L² forcing f, spectral cutoffs converge strongly in the weighted spaces. Approximate forcing in time by smooth finite sums of scalar functions times fixed band-supported constrained vectors.

- Dominated convergence gives P_R→I both spatially and in Bochner L², since the cuts have norm≤1 and strongly converge on each fiber. On finite interval use density of simple functions, regularity of Lebesgue measure and smooth scalar approximants in L².
- Use L3 on differences to obtain convergence in C_t H^s, L²H^(s+1), L²H^(s−1) of derivative. Pass the test-function derivative relation and f=u′+νAu in L² via boundedness A:H^(s+1)→H^(s−1).
- Show equality of the C_t H^s representative and the L² spatial trajectory a.e. in a common lower-scale Hilbert space. Preserve divergence, reality, and periodic zero mode in the limit.

**Gate:** Native weak derivative and actual forcing equation, not just abstract completion.

### WR05C-L5 — Independent trace theorem and exact graph equivalence
For any u in the native intersection X_std=H¹_tH^(s−1)∩L²_tH^(s+1), construct the continuous H^s trace before using it as a graph coordinate.

- On bounded spectral bands, weak time derivative yields the Hilbert-valued absolutely continuous primitive. Can derive it by testing scalar coordinates against a countable dense orthonormal family, using scalar distributional derivative uniqueness, and identify the same Bochner integral; prove this interface rather than assuming it.
- For each band difference z, integrate the identity d||z||_s²/dt=2Re⟨z′,Wz⟩_(s−1) from a time with energy no larger than its average (or use an infimum limit). Thus sup||z||_s²≤T⁻¹||z||²_L²H^(s+1)+2||z′||_L²H^(s−1)||z||_L²H^(s+1). The difference estimate gives uniform trace convergence and identifies the original trajectory a.e.
- Apply cutoff to any zero-datum zero-forcing weak Stokes trajectory; bounded-band integrating factor yields zero, then remove cutoff. This proves native uniqueness.
- S:u↦(u(0),u′+νAu) is bounded and bijective onto the full initial-plus-forcing space. It is an onto isometry specifically for the pullback norm ||u||_G²=||u(0)||_s²+ν⁻¹||u′+νAu||²_L²H^(s−1). Prove two-sided equivalence to the native intersection norm by the trace inequality and L3; ordinary unweighted target norm is also equivalent at fixed ν.

**Gate:** Keep frozen GGH_ENDPOINT.txt standard Hilbert intersection metric and unweighted Y intact. An equivalent graph metric is not an identical metric; adjoints, Gram spectra, normal flows and coercivity must be recalibrated explicitly if using it.

### WR05C-L6 — Actual smooth reference density on Rn and Tn
Use band-supported datum and smooth finite time sums of band-supported forcing vectors in the Stokes inverse.

- Compact frequency support of an L² vector implies its Fourier transform is L¹ with every polynomial moment finite by Cauchy–Schwarz; inverse Fourier representation is spatially C∞. For a sharp cutoff do not claim Schwartz or compact spatial support.
- Bounded-frequency semigroup is smooth in time, so smooth forcing gives all mixed time/space derivatives by bounded multipliers and the L¹ moment estimate. Obtain actual C∞ trajectories on the closed interval, preserving real solenoidality and trace.
- Transport dense coordinate pairs through bounded inverse. Density holds in both equivalent graph and intersection norms, with no nonlinear solution condition on reference centers.

**Gate:** Native actual smooth representatives and strong weighted density, not assumed smoothness of arbitrary rough traces.

## Pinned source anchors

Names are source spellings, not newly elaborated fully qualified types.

| File | Located source declarations | Scope |
| --- | --- | --- |
| LpSpace.lean | [`fourierTransformₗᵢ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L50), [`norm_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89), [`inner_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L93), [`fourier_toTemperedDistribution_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L120), [`fourierInv_toTemperedDistribution_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L132) | Dimension-generic complex L2 Fourier isometry and distribution compatibility, subject to actual ambient instances. Real constraint and weighted space construction remain. |
| Sobolev.lean | [`besselPotential_besselPotential_apply`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L81), [`fourier_besselPotential_eq_smulLeftCLM_fourier_apply`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L136), [`memSobolev_iff_exists_smulLeftCLM_fourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L218), [`MemSobolev.lineDerivOp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L316), [`MemSobolev.laplacian`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L344), [`MemSobolev.fourierMultiplierCLM_of_bounded`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L281) | Actual distribution Sobolev framework with weight 1+|ξ|²; calibrate to 1+4π²|ξ|². The last theorem requires temperate growth and must not be used to assume Leray is smooth at ξ=0. |
| ContinuousLinearMap.lean | [`integral_compLp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L37), [`integral_comp_comm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L69) | Move bounded Fourier/weight/cut operators through Bochner integrals; check actual namespace and integrability. |
| FundThmCalculus.lean | [`Continuous.integral_hasStrictDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L656), [`integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725) | Banach-valued smooth-forcing primitives. Weak derivative to absolutely continuous primitive is a separate argument, not furnished by these continuous-integrand statements. |
| DominatedConvergence.lean | [`tendsto_integral_of_dominated_convergence`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L57), [`tendsto_integral_filter_of_dominated_convergence`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L67) | Norm-square dominated convergence for spectral cuts in space and time; verify measurable representatives. |
| SimpleFuncDenseLp.lean | [`denseRange`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L671) | SimpleFunc dense range in Lp for finite p; combine with finite-interval scalar smooth approximation, preserving vector constraints by fixed spatial coefficients. |
| SmoothApprox.lean | [`UniformContinuous.exists_contDiff_dist_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean#L48), [`ContinuousMap.dense_setOfPred_contDiff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean#L55) | Temporal smoothing supply; not on its own a weighted L2 density theorem. |
| Convolution.lean | [`fourier_bilin_convolution_eq_integral`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/Convolution.lean#L55), [`fourier_bilin_convolution_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/Convolution.lean#L87), [`fourier_mul_convolution_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/Convolution.lean#L119), [`fourier_convolution`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/Convolution.lean#L160) | Later M4.2 product route: convolution identities under their actual integrability/Schwartz hypotheses; not the critical dyadic estimate. |
| RealFourier.lean | [`reflectL2LI`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L165), [`hermitianL2CLM`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L176), [`hermitian_fourier_complexify`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L238), [`exists_fourier_complexify_iff_hermitian_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L261) | Concrete R3 real Fourier conjugacy construction; generic dimension adapter or rederivation required. |
| LerayMultiplier.lean | [`leraySymbol_formula`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L41), [`norm_leraySymbol_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L69), [`leraySymbol_idempotent`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L79), [`leraySymbol_eq_self_iff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L87), [`leraySymbol_neg`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L98), [`frequencyLeray_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L136), [`frequencyLerayCLM`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L163), [`hermitian_frequencyLeray`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L209) | R3 bounded measurable orthogonal projection and conjugacy. General n and weighted/negative-order realization not already supplied. |
| LeraySolenoidal.lean | [`solenoidal_iff_fourier_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271), [`realLeray_eq_self_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L281) | R3 L2 physical distributional divergence equivalence. General n and negative-index distributional equivalence separate. |
| FourierMultipliers.lean | [`gradient_fourier_distribution_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/FourierMultipliers.lean#L102), [`laplacian_fourier_distribution_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/FourierMultipliers.lean#L149), [`laplacian_fourier_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/FourierMultipliers.lean#L198) | Physical derivative symbols in R3; general dimension and order calibration required. |
| HeatSemigroup.lean | [`heatValue`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatSemigroup.lean#L39), [`heatL2_fourier_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatSemigroup.lean#L100), [`heatL2_add_time`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatSemigroup.lean#L137), [`heatL2_continuous`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatSemigroup.lean#L221) | R3 physical heat semigroup; not general-order arbitrary forcing maximal regularity. |
| HeatDuhamelOperator.lean | [`duhamelL2Operator`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L80), [`duhamelL2Operator_norm_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L96), [`duhamelL2Operator_zero_trace`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L102) | R3 L2 forcing-to-continuous-L2 Duhamel operator. Not L2 H^(s−1)→native maximal-regularity graph. |
| HeatGenerator.lean | [`heatH1_velocity_timeDerivative_memLp_two`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatGenerator.lean#L294), [`heatH1_velocity_integrated_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatGenerator.lean#L315) | R3 free H1 heat trajectory and actual integrated evolution; no arbitrary forced critical extension. |
| SharpCutoff.lean | [`sharpCutoff_fourier_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean#L80), [`sharpCutoff_realLeray`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean#L139), [`solenoidal_sharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean#L152) | R3 sharp ball cutoff, preserves divergence-free. In Rn the ball projection is infinite rank, not a finite Galerkin basis. |
| Approximation.lean | [`tendsto_frequencyMultiplier_cutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L65), [`tendsto_sharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L106), [`tendsto_physicalH1SharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L125) | R3 L2/H1 strong frequency convergence; extend all weighted spaces and Bochner norms by dominated convergence. |
| FourierL1L2.lean | [`fourierInv_integral_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/FourierL1L2.lean#L89), [`inverseL1Representative_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/FourierL1L2.lean#L123), [`contDiff_inverseL1Representative`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/FourierL1L2.lean#L138) | R3 inverse Fourier representative and differentiability under moment hypotheses; compact frequency support yields all finite moments by Cauchy–Schwarz. General n must be realized. |

## Boundaries

- Source spellings and exact line anchors inspected at pinned revisions; not elaborated theorem types or new dependency adoption.
- No local or Netcup Lean/Lake/kernel execution, hash calculation, certification or evidence promotion.
- No change to the original 47 bridge rows, CH01, AB63, macro goal or canonical construction order.

[Machine-readable dossier](WR05C_ALL_DIMENSIONAL_LINEAR_INDEX.json) · [Periodic critical refinement](WR05C_PERIODIC_NATIVE_INDEX.md) · [Construction index](BRIDGE_CONSTRUCTION_INDEX.md)
