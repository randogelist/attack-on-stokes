# WR05C-L2T · Periodic Stokes on finite Fourier cutoffs

**B-Tier status.** Derived on the registered inputs.

**Target.** For n≥2 solve the real solenoidal Stokes system on each symmetric mean-zero unit-torus cutoff. Obtain the exact finite square identity and a cutoff-independent estimate.

**Hypotheses.** Use the unit-period physical eigenvalue, n velocity components, conjugate mode pairs, transverse initial data and forcing. Distinguish the continuous-time forcing core from L² forcing.

**Bridge inputs.** `WR05C-L1`.

### S1

**A symmetric finite set of nonzero modes carries an actual periodic Stokes trajectory.**

For each k put y_k(t)=exp(−νλ_k t)[a_k+∫₀ᵗexp(νλ_k q)f_k(q)dq]. Square-integrable forcing is integrable on [0,T]. The scalar primitive is absolutely continuous, solves y′_k+νλ_k y_k=f_k a.e. and starts at a_k. Conjugate pairs and k·y_k=0 follow from the same scalar multiplier. Fourier synthesis is a real, divergence-free trigonometric polynomial with that trace.

### S2

**The finite sum has an exact energy identity in both metrics.**

With m=δ+λ, δ=0 or 1, set E_r=Σm^r|y_k|², K=E_s−δE_(s−1), G_t=E_s(0)+ν⁻¹∫₀ᵗ‖f‖²_(s−1). Expanding the forcing square produces the cross term K′. Thus K(t)+ν⁻¹∫‖y′‖²_(s−1)+ν∫‖Ay‖²_(s−1)=G_t−δE_(s−1)(0). At δ=0 this controls the homogeneous H^(s+1) integral exactly.

Uses [S1](#s1).

### S3

**The torus gap gives uniform inhomogeneous trace and smoothing bounds.**

For δ=1, m≤2λ since λ≥4π². In E_s′=2 Re⟨f,my⟩_(s−1)−2ν⟨Ay,my⟩_(s−1), Young absorbs the m² term and gives E_s′≤ν⁻¹‖f‖²_(s−1). Also m/λ≤g=1+(4π²)⁻¹. Hence sup E_s≤G_T and ν∫‖y‖²_(s+1)≤g²G_T on every finite cutoff.

Uses [S2](#s2).

**Scope of the conclusion.** The finite formula treats L² forcing through its absolutely continuous primitive. Pointwise time differentiation requires a continuous forcing representative. The finite-cutoff Lean candidate covers only its declared source scope.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_2/WR05C-L2T.txt) · [GGH_PERIODIC_STOKES_CUTOFF_ASSEMBLY](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/Spine/M04/PeriodicStokesCutoff.lean#L78) · [field_coeff](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalFourierSynthesis.lean#L46)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`unitModes`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Fourier.lean#L29) (def). Defines the finite arbitrary-dimensional nonzero integer modes satisfying the squared-radius cutoff.
- [`periodicGalerkinRhs`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Dynamics.lean#L25) (def). Defines the arbitrary-dimensional lattice physical RHS with viscous term −ν(2π)²|k|²v and negative Leray-projected transport.
- [`caloricVolterra_hasDerivAt`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/QuasiFeffermanB/CaloricConvolution.lean#L56) (theorem). For scalar continuous f the Volterra integral satisfies y′=κf−νκ²y in the interval interior. This source kernel carries an extra factor κ.
- [`hasDerivWithinAt_complex_normSq`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/GalerkinAlgebra.lean#L226) (theorem). Scalar complex chain rule gives the real part 2 Re(conj(y)y′) for differentiation of the squared norm.

1. [S1](#s1). *Cutout input:* `unitModes`, `periodicGalerkinRhs`, `caloricVolterra_hasDerivAt`. Use the nonzero lattice cutoff and its physical decay rate λ=(2π)²|k|². The scalar real source computes the retarded derivative for κf rather than f. Integrating the arbitrary complex forcing coordinate directly, including only nonzero modes, yields y′+νλy=f a.e. and preserves both constraints.

2. [S2](#s2). *Cutout input:* `hasDerivWithinAt_complex_normSq`. The scalar complex chain rule supplies the cross term when summing the weighted forcing square. For either m=δ+λ this integrates to the dossier identity with K=E_s−δE_(s−1).

3. [S3](#s3). *Cutout input:* `unitModes`, `periodicGalerkinRhs`. Nonzero lattice frequencies in the physical symbol satisfy λ≥4π². Hence m≤2λ and m/λ≤1+(4π²)⁻¹ in the inhomogeneous scale, giving the cutoff-independent trace and smoothing bounds.

**Target identity.** K(t)+ν⁻¹∫‖u′‖²_(s−1)+ν∫‖Au‖²_(s−1)=G_t−δE_(s−1)(0), K=E_s−δE_(s−1), δ∈{0,1}, G_t=E_s(0)+ν⁻¹∫₀ᵗ‖f‖²_(s−1).

**Closure.** The indexed ingredients fix the scalar evolution, derivative and torus normalization. Summing the integrated identity for arbitrary L² forcing and both metrics gives the stated finite-band linear construction.

### Lean formalization plan

[Lean source for `Spine.Bridges.WR05C_L2T`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/WR05C_L2T.lean) · conclusion `AttackOnStokes.Bridges.WR05C_L2T.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) A symmetric finite set of nonzero modes carries an actual periodic Stokes trajectory. | — |
| `step2` | [S2](#s2) The finite sum has an exact energy identity in both metrics. | [S1](#s1) |
| `step3` | [S3](#s3) The torus gap gives uniform inhomogeneous trace and smoothing bounds. | [S2](#s2) |
<!-- end: local Lean endpoint chain -->
