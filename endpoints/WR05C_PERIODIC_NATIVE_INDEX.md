# WR05C — periodic critical native index (round 10)

**B-Tier static indexing; not Lean proof evidence.** Scoped to the unit-period real, solenoidal, mean-zero three-torus with positive viscosity and finite positive horizon. Additive refinement of WR05C-L1–L6, M4.1, M4.2, M4.5 and CH01. The 48 construction targets and original order are unchanged.

Base: `ecf3b507c80b1dced48d1240aadfad63d62a1eb7`. Observed provider: `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted). SmallH12 source: `572fd9ee69a6b641f435cbfb2ef74e034809c583`.

## Exact periodic Stokes coordinate target

Let s=1/2, A=−Δ and λₖ=(2π|k|)² for nonzero k. For finite smooth coefficient trajectories solving u′+νAu=f, the proposed exact identity follows by expanding the forcing square and integrating the cross term:

```math
\boxed{\|a\|_{\dot H^s}^2+\nu^{-1}\int_0^t\|f\|_{\dot H^{s-1}}^2=\|u(t)\|_{\dot H^s}^2+\nu^{-1}\int_0^t\|u'\|_{\dot H^{s-1}}^2+\nu\int_0^t\|u\|_{\dot H^{s+1}}^2.}
```

This yields difference bounds independent of cutoff. The actual trajectory Hilbert norm is the initial-plus-forcing squared-sum, with weight ν⁻¹; the map must be proved onto the full coordinate space and its inverse must solve Stokes. The above identity is a mathematical construction candidate, not an already audited declaration.

## Refined implementation slots

| Slot | Target | Acceptance boundary |
| --- | --- | --- |
| WR05C-L1 | Periodic critical real constrained Hilbert triple | Real constrained spaces, not bare complex coefficients or an assumed physical equivalence. Prove closure for negative q via continuous coefficient evaluation. |
| WR05C-L2 | Finite real Stokes solution | Use FTC on smooth forcing and existing forced real-mode constructor for real/imaginary parts. No supplied primitive or existing solution as theorem premise. |
| WR05C-L3 | Uniform exact homogeneous energy identity | Expand |y'+νλy|², use λ^s d|y|²/dt for the cross term and integrate finite sum; actual physical weights and complex/real component normalization. This exact homogeneous identity is a new derivation to formalize; the old inhomogeneous Gronwall lemma remains unchanged. |
| WR05C-L4 | Completion and integral evolution | Use matching actual Bochner classes and coefficient maps; no arbitrary Hilbert completion detached from PDE. For time dependent cutoffs prove a.e. strong convergence and dominated convergence with uniform contractions; approximate finitely many real forcing coordinates by smooth functions preserving constraints. |
| WR05C-L5 | Native trace, uniqueness, onto Stokes graph isometry | Choose the ℓ² direct sum, not an uncalibrated product norm. Verify the source trace theorem on arbitrary forced trajectories, not just small-data NSE; weak derivative, equality of representatives, and inverse are native. |
| WR05C-L6 | Smooth native reference core | Approximate datum and forcing independently in the native Hilbert coordinates; actual smooth periodic space-time representatives on the closed horizon. M4.5 consumes this result. |

## Source anchors (pinned, static)

| File | Located declaration headers | Scope / remaining adapter |
| --- | --- | --- |
| CriticalSpaces.lean | [`criticalSobolevInnerProductSpace`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L191), [`criticalSobolevRepr`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L194), [`criticalSobolevCompleteSpace`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L203), [`criticalSobolevNormedSpaceReal`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L206), [`criticalSobolev_norm_sq`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L228), [`criticalSobolevCoeff`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L244), [`criticalCoeff_continuous`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L258) | Exact weighted complex Hilbert space, real scalar restriction and continuous coordinate evaluation. Must form the real constrained closed subspace, including at q=-1; complex Hilbert space alone is not the physical datum space. |
| CriticalSpacesCutoff.lean | [`criticalSobolevCutoff`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean#L45), [`criticalSobolevCutoff_norm_le`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean#L77), [`criticalSobolevCutoff_eq_cutoffCoeff`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean#L87), [`criticalSobolevCutoff_tendsto`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean#L123), [`criticalFiniteSobolev_tendsto`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean#L170) | Finite Fourier contractions converging strongly. Constraint preservation, time L2 convergence and smooth temporal approximation must be proved. |
| CriticalSpacesEmbedding.lean | [`criticalSobolevLower`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesEmbedding.lean#L68), [`criticalSobolevLower_norm_le`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesEmbedding.lean#L81) | Coefficient-preserving lower-scale contraction; identifies the same solution across the critical triple. |
| SobolevFourierConstraints.lean | [`torusSobolevH0_reality_of_tendsto`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevFourierConstraints.lean#L36), [`torusSobolevH0_solenoidal_of_tendsto`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevFourierConstraints.lean#L46), [`torusSobolevH0_zero_mode_of_tendsto`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevFourierConstraints.lean#L59) | H0 closure pattern only; lift to arbitrary q using criticalCoeff_continuous, including negative q. Do not silently use H0 embedding at negative order. |
| CriticalTracePrimitive.lean | [`criticalTracePrimitiveCoeff`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean#L15), [`criticalTracePrimitive_integrable_coords`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean#L36), [`criticalTracePrimitive_absolutelyContinuous`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean#L52), [`criticalTracePrimitive_ae_hasDerivAt`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean#L68), [`CRITICAL_HHALF_STRONG_TRACE_OF_INTEGRAL_EVOLUTION`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean#L93) | Direct periodic critical trace adapter: requires L2 H3/2, L2 H-1/2 derivative and a.e. coefficient integral evolution, returns continuous H1/2 exact trace and a.e. equality to lower-scale state. |
| CriticalTimeDerivative.lean | [`criticalFiniteSobolev_laplacian_neg_one_norm`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTimeDerivative.lean#L47) | Finite homogeneous Laplacian norm equality, extend by cutoff and coefficient identification with A=-Δ. |
| CriticalFourierInterpolation.lean | [`finite_vector_weighted_fourier_interpolation`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L41), [`criticalEnergy_interpolation`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L87), [`criticalEnergy_interpolation_sqrt`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L97), [`criticalEnergy_two_eq_coefficientDissipation`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L107) | Finite weighted interpolation; pass to full norms and time integration. |
| CriticalNegativeTransport.lean | [`FINITE_CRITICAL_NEGATIVE_TRANSPORT_BOUND`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNegativeTransport.lean#L76) | Uniform diagonal estimate on real finite coefficient arrays; derive symmetric mixed bound by real polarization only after identifying the same bilinear projected transport and exact output cutoff. |
| CriticalNegativeEnergy.lean | [`criticalProjectedTransport`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNegativeEnergy.lean#L25), [`criticalProjectedTransport_solenoidal`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNegativeEnergy.lean#L73), [`criticalProjectedTransport_reality`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNegativeEnergy.lean#L78) | Exact projected coefficient transport and reality/solenoidality; output zero mode and cutoff identification still require proof. |
| FourierTransport.lean | [`fourierTensorCoefficient_add_left`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierTransport.lean#L117), [`fourierTensorCoefficient_add_right`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierTransport.lean#L126), [`divergenceTransportCoefficient`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierTransport.lean#L180), [`fourierTensorCoefficient_eq_sum`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierTransport.lean#L196), [`coefficientTransport_eq_divergenceTransport`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierTransport.lean#L227) | Bilinear coefficient/convolution supply and diagonal divergence-form identification on solenoidal finite inputs; construct the symmetric mixed physical operator and output cutoff agreement. |
| ScalarDecay.lean | [`GGH_FINITE_SPECTRAL_STOKES_DIFFERENTIAL`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L183), [`GGH_STOKES_INHOMOGENEOUS_ENERGY_BUDGET`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L234), [`GGH_STOKES_FORCED_MODE_CONSTRUCTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L295) | Finite real forced scalar construction and inhomogeneous energy support. The homogeneous exact square identity below is a proposed new mathematical refinement, not the existing compiled theorem. |

Most important direct reuse: `CRITICAL_HHALF_STRONG_TRACE_OF_INTEGRAL_EVOLUTION` assumes actual L²H³⁄² state, L²H⁻¹⁄² time derivative and a.e. integral coefficient agreement, and returns a continuous H¹⁄² representative with exact initial trace. Establish those hypotheses for the forced Stokes completion. Do not assume continuity as input.

## M4.2 and CH01: alternative symmetric mixed estimate route

### 1. Finite real polarization
Let q_N(x) be the diagonal finite projected transport with ||q_N(x)||_{-1/2}≤D||x||_1². Identify q_N(x)=S_N(x,x) for one real symmetric bilinear S_N at fixed N. Polarization S_N(x,y)=[q_N(x+y)-q_N(x-y)]/4, applied to unit-normalized nonzero x,y and the real Hilbert parallelogram law, gives ||S_N(x,y)||_{-1/2}≤D||x||_1||y||_1; handle zero inputs separately.

**Gate:** For each finite input pair choose an output cutoff containing the entire convolution support, prove equality to the physical projected transport including zero mode and normalization. Do not infer the unsymmetrized mixed estimate from a diagonal bound.

### 2. Full symmetric spatial extension
Use dense finite constrained inputs and the uniform bilinear difference bound to extend to H^1 × H^1 → H^(-1/2). Identify output coefficientwise with physical symmetrized Leray convection. Source FourierTransport provides bilinear coefficient candidates.

**Gate:** Prove coefficient/convolution identification, closedness of constraints and physical weak equation.

### 3. Trajectory interpolation and response
Finite weighted interpolation extends to ||u||_{H^1}²≤||u||_{H^(1/2)}||u||_{H^(3/2)}. L3 yields ||u||_{L4 H^1}≤ν^(-1/4)||u||_X. Set Q(u,v)=-StokesInverse(0,S(u,v)); then ||Q(u,v)||_X≤D/ν ||u||_X||v||_X and F(u)=u-Q(u,u).

**Gate:** Exact signed projected PDE, graph norm, measurability and trace-zero forcing; this proposed constant is for the homogeneous periodic graph and D is the source bound, not a new optimum.

### 4. Causal diagonal smallness
Use initial datum as a separate coordinate and disjoint time-restricted forcing coordinates in the ℓ² Stokes sum. The linearized K_v h=Q(v,h)+Q(h,v) is causal, its diagonal cell bound on zero-trace cell inputs is ≤2Dν^(-3/4)||v||_{L4 H^1(I_j)}. Partition by absolute continuity of the L4 integral to make each diagonal norm <1/2; use the existing finite-cell/orthogonal-cut inverse route and retain full off-diagonal terms.

**Gate:** Calibrate causal restriction, cell Stokes norm and local bound; prove operator block decomposition and identify actual inverse. No claim of global smallness of K_v for arbitrary v.

### 5. CH01 exact representative
For the same globally regular SmallH12 solution and each finite T, use bounded inverse at u, smooth graph density, inverse stability and exact quadratic remainder to obtain strict admission at smooth v with ξ=a−trace(v). Preserve the entire original source radius.

**Gate:** Consume exact pinned source root and verify its physical graph and derivative are the same witness. No new axiom or reduction to a smaller zero-reference ball.


Existing abstract finite-cell and inverse source, historical local Stokes work evidence and existing Mathlib/Bochner index entries remain separate from this native construction.

## Boundary

- This is not completion of all-dimensional M4. R^n low frequencies and Bessel/physical-frequency norm calibration need separate inhomogeneous estimates; do not extend the homogeneous periodic identity to zero modes by assumption.
- All source declarations are static observations or historical compile-only support as marked. No new exact Lean signatures elaborated, imports adopted, Lean/kernel execution, hash calculation, theorem audit, final certification or evidence promotion.
- No change to CH01 radius, macro goal, 47 original bridge rows, AB63, or M7/M8. Internal slot labels are not new public theorem targets.

[Machine-readable dossier](WR05C_PERIODIC_NATIVE_INDEX.json) · [Construction index](BRIDGE_CONSTRUCTION_INDEX.md) · [CH01](GGH_CHARACTERISATION.json)
