# WR05C-L1 · Weighted real solenoidal Fourier spaces

**B-Tier status.** Derived on the registered inputs.

**Target.** Construct the real Hilbert scale in Fourier coordinates for physical multiplier λ=4π²|ξ|², with bounded real and transverse constraints and compatible cutoffs.

**Hypotheses.** Use a symmetric frequency measure and even scalar weight m=δ+λ bounded below on retained frequencies. Count nonzero lattice modes on the unit torus and use Lebesgue measure on Euclidean space.

$$
H^r_\sigma\simeq\{c\in L^2(m^r\,d\mu;\mathbb C^d):c(-\xi)=\overline{c(\xi)},\ \xi\cdot c(\xi)=0\},\qquad P_Rc\longrightarrow c.
$$

### S1

**The physical Fourier scale is a real Hilbert space at each real order r.**

Put λ=4π²|ξ|², m=1+λ, or m=λ on the nonzero unit-torus lattice. Multiplication by m^(r/2) is unitary from weighted coefficient L² onto unweighted L², with inverse m^(−r/2). Use counting measure on the lattice and Lebesgue measure on ℝⁿ.

### S2

**Reality, solenoidality and their spectral truncations are closed constraints.**

Conjugate reflection Jc(ξ)=conj(c(−ξ)) is a real-linear isometric involution. P(ξ)=I−ξ⊗ξ/|ξ|² is an even real orthogonal projection away from zero. Set P(0)=I in ℝⁿ and delete the torus zero mode. The commuting bounded maps (I+J)/2 and P project onto the common fixed space and commute with every even scalar cutoff.

Uses [S1](#s1).

### S3

**These coefficients realize the physical divergence-free distributions, including at negative r.**

Polynomial growth of m^(−r/2) bounds the action on Schwartz tests by weighted Cauchy–Schwarz. With phase exp(2πix·ξ), distributional divergence transforms to 2πiξ·c. Local integrability gives its vanishing exactly when ξ·c=0 a.e. Using weighted Plancherel, changing the weight to 1+|ξ|² changes either comparison constant by at most (2π)^|r|.

Uses [S2](#s2).

### S4

**Symmetric spectral cutoffs converge in each physical Sobolev norm.**

For $c$ in the order-$r$ space let $P_R c=\mathbf{1}_{\lambda\le R}c$. The squared error is $\int_{\lambda>R}m^r|c|^2\,d\mu\to0$ by integrability. Evenness preserves the two constraints from S2. This applies to counting and Lebesgue frequency measures, including negative $r$.

Uses [S2](#s2).

**Scope of the conclusion.** The Euclidean scale here is inhomogeneous. Removing the single null frequency does not create a spectral gap. Statements of norm equality use the physical weight on both sides.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/WR05C-L1.txt) · [criticalSobolevRepr](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L194) · [norm_fourier_eq](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`criticalSobolevRepr`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalSpaces.lean#L194) (def). Periodic 3D complex coefficient isometry at the encoded orders q/2 into weighted coordinates in ℓ².
- [`exists_fourier_complexify_iff_hermitian_eq`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L261) (theorem). In Euclidean 3D L², Hermitian frequency vectors are exactly Fourier transforms of complexified real vectors.
- [`isClosed_hermitian`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/FRONTIER_A_ENERGY_SLICING_SQUARE_2REPAIR_RC1_CANDIDATE/FrontierHermitianClosed.lean#L73) (theorem). The Hermitian-a.e. frequency subspace of the 3D Euclidean vector L² model is closed.
- [`physical_coeff_solenoidal`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/DimensionInitial.lean#L312) (theorem). Fourier coefficients of each admissible smooth periodic field are transverse in arbitrary dimension.
- [`fourier_weak_derivative_distribution`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/FRONTIER_A_ENERGY_SLICING_SQUARE_2REPAIR_RC1_CANDIDATE/FrontierAWeakFourierDistribution.lean#L24) (theorem). A weak directional derivative of a Euclidean 3D L² field becomes multiplication by 2πi⟨ξ,m⟩ in tempered distributions.
- [`divergence_field`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalFourierDerivatives.lean#L89) (theorem). In arbitrary periodic dimension, a transverse array with all polynomial ℓ¹ moments synthesizes a divergence-free field.
- [`criticalSobolevCutoff_tendsto`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean#L123) (theorem). The 3D periodic Sobolev cutoffs converge strongly at every integer-encoded order q/2.

1. [S1](#s1). *Cutout input:* `criticalSobolevRepr`. The periodic complex 3D representation realizes the coefficient reweighting in its scale. Multiplication by m^(r/2) and its inverse give the real-order weighted ℓ²/L² identification for both dimensional branches.

2. [S2](#s2). *Cutout input:* `exists_fourier_complexify_iff_hermitian_eq`, `isClosed_hermitian`, `physical_coeff_solenoidal`. On ℝ³ the Hermitian condition has the correct real-field interpretation and is closed. Periodic admissible coefficients are transverse in all d. The real closed weighted subspace in general follows by commuting the even scalar weight with conjugate reflection and the pointwise orthogonal Leray projection.

3. [S3](#s3). *Cutout input:* `fourier_weak_derivative_distribution`, `divergence_field`. The 3D Euclidean weak derivative has the requisite 2πi symbol, and rapid transverse periodic arrays synthesize divergence-free fields in any d. For general r, weighted Cauchy–Schwarz on tests defines the tempered distribution and the locally integrable Fourier multiplier identifies divergence a.e.

4. [S4](#s4). *Cutout input:* `criticalSobolevCutoff_tendsto`. At periodic 3D half-integer orders the asserted convergence is realized. For each general weight the error squared is the integral or sum of m^r|c|² over λ>R, tending to zero by integrability.

**Target identity.** H^r_σ ≃ {c∈L²(m^r dμ) : c(−ξ)=conj(c(ξ)), ξ·c(ξ)=0}, and ‖P_R c−c‖_r→0.

**Closure.** The sources realize separate periodic and Euclidean specializations. The weighted real, transverse isometries at every real order on both domains and their cutoff compatibility follow from the common argument.

### Lean formalization plan

[Lean source for `Spine.Bridges.WR05C_L1`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/WR05C_L1.lean) · conclusion `AttackOnStokes.Bridges.WR05C_L1.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) The physical Fourier scale is a real Hilbert space at each real order r. | — |
| `step2` | [S2](#s2) Reality, solenoidality and their spectral truncations are closed constraints. | [S1](#s1) |
| `step3` | [S3](#s3) These coefficients realize the physical divergence-free distributions, including at negative r. | [S2](#s2) |
| `step4` | [S4](#s4) Symmetric spectral cutoffs converge in each physical Sobolev norm. | [S2](#s2) |
<!-- end: local Lean endpoint chain -->
