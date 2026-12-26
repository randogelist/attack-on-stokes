# D2-EUCLID · ARITHMETICAL_CINF_SIGMA_DIMENSIONAL_EUCLIDEAN

**B-Tier status.** Derived on the registered inputs.

**Target.** For finite d≥2, identify the real H∞ solenoidal core on R^d with the projective intersection of transverse, Hermitian weighted L² spaces over Lebesgue frequency space, with equality of the calibrated Sobolev norms at each order. State the distinct Schwartz-space version when using the native Euclidean datum.

**Hypotheses.** Use Lebesgue frequency measure, the unitary Fourier transform with phase 2πx·ξ and physical weight 1+4π²|ξ|². All frequency conditions hold almost everywhere. Reality is conjugate reflection, transversality is ξ·b(ξ)=0. Negative-order conclusions use the corresponding distribution space.

**Bridge inputs.** `WR05C-L1`.

[All-dimensional Emporer extension](../../PriorityBase/EmporerAllDimensions/ANALYTICAL_EMPORER_ALL_DIMENSIONS_B-TIER.txt) · Sections 1 and 4 retain Lebesgue frequencies through a Fourier expansion within each cell. Section 7 shows why a finite divergence-free input can require an infinite coefficient array. This is a paper result.

### S1

**Plancherel realizes each real solenoidal Hᵐ(Rᵈ) as a closed constrained weighted L² space.**

Use the unitary transform with forward phase exp(−2πix·ξ). For w(ξ)=1+4π²|ξ|², the squared Bessel potential norm is exactly ∫w^m|b|². Conjugation of the physical field corresponds to b(ξ)↦conj b(−ξ); the Fourier transform of its distributional divergence is 2πi ξ·b. Inverse Plancherel therefore takes Hermitian, transverse b back to a real solenoidal field. Equalities are a.e.

### S2

**Intersecting all orders gives an equivalence of Fréchet spaces and smooth representatives.**

The transforms and their inverses agree at every integer order because they are restrictions of the same L² transform. For any multi-index of length r and an integer m>r+d/2, Cauchy–Schwarz bounds ∫|ξ|ʳ|b| by (∫|ξ|²ʳw^{-m})¹ᐟ²‖w^{m/2}b‖₂. Each differentiated inverse Fourier integral therefore converges absolutely and defines a continuous derivative. Equality of each defining Fourier seminorm gives continuity in both directions.

Uses [S1](#s1).

### S3

**The native angular test and the Schwartz version have precise additional conventions.**

In ModifiedNSE.Euclidean the angular variable is q=2πξ, angularFourier(q)=b(q/(2π)), and inverseVolumeFactor=(2π)^{-d}. Changing variables brings weighted norms back to the cycle-frequency formula. On Schwartz space the Fourier transform preserves all joint frequency derivatives and polynomial weights; Hermitian and transverse Schwartz spectra give precisely the solenoidal real Schwartz data. The all-order weighted L² description alone only imposes spatial Sobolev regularity.

Uses [S1](#s1).

**Scope of the conclusion.** Paper construction using the dimension-generic linear Fourier input. A native adapter must implement the a.e. real/vector inverse and reconcile the angular measure. A countable dictionary of approximants is distinct from this full continuum-frequency coefficient model.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_2/D2-EUCLID.txt) · [hermitian_fourier_complexify](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L238) · [exists_fourier_complexify_iff_hermitian_eq](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L261) · [Datum](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L77)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`exists_fourier_complexify_iff_hermitian_eq`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L261) (theorem). On the actual R³ L² classes, a complex spectrum is the Fourier transform of a real vector field iff it is fixed by conjugate reflection.
- [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.solenoidal_iff_fourier_transverse`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271) · [selector BA02](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/CompilePackets/BridgeAnchors/endpoints/BA02/Check.lean) (theorem). Identifies physical solenoidality of an R³ L² vector field with transverse Fourier coefficients.
- [`spatialWeakGradient_iff_fourier_ae`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/H1FourierReverse.lean#L203) (theorem). Both directions of the physical weak spatial gradient versus the 2π-frequency derivative multiplier in R³.
- [`angularFourier`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L35) (def). For any finite d the source angular spectrum evaluates the L² Fourier transform at q/(2π).
- [`spectralMoment`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L43) (def). Angular moment of integer order m integrates |q|^m times the component squares with inverseVolumeFactor d=(2π)⁻ᵈ.
- [`Datum`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L77) (structure). All-dimensional whole-space datum is a divergence-free Schwartz map on Euclidean space.

1. [S1](#s1). *Cutout input:* `exists_fourier_complexify_iff_hermitian_eq`, `MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.solenoidal_iff_fourier_transverse`, `spatialWeakGradient_iff_fourier_ae`. R³ gives the actual reality, divergence and derivative conventions. Apply dimension-generic unitary Plancherel componentwise with weight (1+4π²|ξ|²)^m. Multiplication by 2πi ξ represents distributional divergence, and conjugate reflection characterizes the real inverse. This gives both directions at each integer order.

2. [S2](#s2). *B-Tier deduction.* Pass the common L² transform and inverse through the projective intersection from S1. For r≥0 choose m>r+d/2; Cauchy–Schwarz with |ξ|^r(1+4π²|ξ|²)^{-m/2} gives integrability for differentiated inversion and continuity in each defining seminorm.

3. [S3](#s3). *Cutout input:* `angularFourier`, `spectralMoment`, `Datum`. Substitute q=2πξ: dq=(2π)^d dξ and the source prefactor cancels the Jacobian. For its actual Schwartz datum one also transports all frequency derivatives and polynomial weights using the Schwartz Fourier automorphism. Weighted L² moments of b alone characterize the H∞ version.

**Target identity.** ‖u‖²_Hᵐ=∫(1+4π²|ξ|²)^m|b(ξ)|²dξ, b(−ξ)=conj b(ξ), ξ·b(ξ)=0 a.e.; b_angular(q)=b(q/(2π)).

**Closure.** The concrete reality/transversality equivalences are local R³ witnesses; the dimension-generic angular convention and Schwartz contract are also local. The full real solenoidal all-order equivalence in the chosen d is the paper argument.

### Lean formalization plan

[Lean source for `Spine.Bridges.D2_EUCLID`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D2_EUCLID.lean) · conclusion `AttackOnStokes.Bridges.D2_EUCLID.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) Plancherel realizes each real solenoidal Hᵐ(Rᵈ) as a closed constrained weighted L² space. | — |
| `step2` | [S2](#s2) Intersecting all orders gives an equivalence of Fréchet spaces and smooth representatives. | [S1](#s1) |
| `step3` | [S3](#s3) The native angular test and the Schwartz version have precise additional conventions. | [S1](#s1) |
<!-- end: local Lean endpoint chain -->
