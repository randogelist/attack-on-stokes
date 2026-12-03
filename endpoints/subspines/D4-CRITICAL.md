# D4-CRITICAL · CRITICAL_SMALL_DIMENSIONAL_EXTENSION

**B-Tier status.** Derived on the registered inputs.

**Target.** For d≥2, s=d/2−1 and each chosen domain, prove global physical regularity and a finite critical-action bound for finite-energy solenoidal data satisfying D_d‖a‖Ḣˢ<ν. Report the constant, normalization and data class separately for each domain. The original periodic d=3 ball stays governed by CH01 and its source C_NL.

**Hypotheses.** Work in inhomogeneous H^s for finite-energy data, with homogeneous physical derivative norms in the absorption estimate. Set the mean to zero on T^d and retain the independent L² control at Euclidean low frequency. Establish a dimension/domain-specific calibrated homogeneous convection bound; the source estimate at s=1/2 is a three-dimensional anchor.

**Bridge inputs.** `M4.2`, `M3.1`.

$$
\mu=\|a\|_{\dot H^{d/2-1}},\quad \delta=\nu-D_{d,\Omega}\mu>0\quad\Longrightarrow\quad\int_0^\infty\|u(t)\|_{\dot H^{(d-1)/2}}^4\,dt\le\frac{\mu^4}{2\delta}.
$$

### S1

**A calibrated homogeneous diagonal constant exists in each physical domain.**

Let $s=d/2-1$, $\alpha=s+1/2$ and $\ell(z)=2\pi|z|$. For $d>2$ take
$$D_{d,\Omega}^2=\sup_{z\in\widehat\Omega\setminus\{0\}}\ell(z)^{2s}\int_{\eta\ne0,z}[\ell(\eta)\ell(z-\eta)]^{-2\alpha}\,d\mu(\eta).$$
For $\Omega=\mathbb R^d$, use Lebesgue measure. Scaling removes $|z|$, the singularities at $0,z$ are integrable since $2\alpha=d-1<d$, and $4\alpha=2d-2>d$ controls the tail. For the unit torus, $z,\eta\in\mathbb Z^d$ and the measure is counting measure. Near either endpoint, sum the factor $|k|^{1-d}$ out to radius $|z|/2$ to obtain $O(|z|)$, with the other factor $O(|z|^{1-d})$. In the remaining region of size $O(|z|)$ both factors are $O(|z|^{1-d})$. The far dyadic annuli form a geometric series with ratio $2^{2-d}$. Multiplication by $|z|^{2s}$ bounds all four contributions uniformly.

Weighted Cauchy–Schwarz in the convolution and Fubini give $\|u\otimes u\|_{\dot H^s,\,z\ne0}\le D_{d,\Omega}\|u\|_{\dot H^\alpha}^2$ with Euclidean vector and Frobenius tensor norms. Projected divergence costs $\ell(z)$ and interpolation gives $|\langle B(u,u),u\rangle_{\dot H^s}|\le D_{d,\Omega}\|u\|_{\dot H^s}\|u\|_{\dot H^{s+1}}^2$. In $d=2$, set $D_{2,\Omega}=0$ for this diagonal estimate by the ordinary solenoidal energy cancellation.

### S2

**Every finite-energy solenoidal datum in the stated class starts a unique local physical critical graph trajectory.**

On the unit torus impose zero mean. On Z_h=L⁴(0,h;H^α), the inhomogeneous M4.2 product bound and M4.1 inverse give ‖Q_h(v,w)‖_Z≤b‖v‖_Z‖w‖_Z with b=D_inh exp(ν)ν^(−3/4) for 0<h≤1. For the heat lift E_ha, absolute continuity in time gives ‖E_ha‖_Z→0 as h↓0. If 4b‖E_ha‖_Z<1, v↦E_ha+Q_h(v,v) contracts the radius 2‖E_ha‖_Z ball. Its physical forcing −B(v,v) belongs to L²H^(s−1), hence the solution is in the native graph with strong H^s trace a. M4.2 gives uniqueness in this graph class. M3.1 gives ordinary NSE with calibrated pressure and smoothness of this same solution on every compact positive-time interval.

### S3

**The rough-data solution obeys both energy budgets throughout its maximal interval.**

On [ε,t] inside existence, M3.1 gives arbitrarily high Sobolev regularity. Test by u and by (−Δ)^s u there, using Fourier cutoffs to justify the latter pairing. On ℝᵈ integration by parts in L² is justified by spatial cutoff and the smooth finite-energy bounds. Let ε↓0 using the strong H^s trace and local L²H^(s+1). The ordinary identity gives ‖u(t)‖₂²+2ν∫₀ᵗ‖∇u‖₂²=‖a‖₂². For μ=‖a‖_(Ḣ^s) and δ=ν−Dμ>0 the diagonal estimate gives ½(d/dt)‖u‖²_(Ḣ^s)+(ν−D‖u‖_(Ḣ^s))‖u‖²_(Ḣ^(s+1))≤0. For D>0 continuity precludes a first exit through any level between μ and ν/D because energy is nonincreasing up to that exit. For D=0 use the ordinary identity. Thus ‖u(t)‖²_(Ḣ^s)+2δ∫₀ᵗ‖u‖²_(Ḣ^(s+1))≤μ². In particular, with $\delta=\nu-D_{d,\Omega}\mu>0$ the dissipative margin is uniform for this datum.

Uses [S1](#s1), [S2](#s2).

### S4

**The homogeneous bound controls the inhomogeneous continuation criterion on every finite interval.**

Homogeneous interpolation gives ∫₀ᵗ‖u‖⁴_(Ḣ^α)≤(sup‖u‖²_(Ḣ^s))∫₀ᵗ‖u‖²_(Ḣ^(s+1))≤μ⁴/(2δ). The physical weight (1+ℓ²)^α≤C_α(1+ℓ^(2α)) then gives ∫₀ᵗ‖u‖⁴_(H^α)≤C′_α[t‖a‖₂⁴+μ⁴/(2δ)]. This bounds all low Euclidean frequencies. On the mean-zero unit torus the spectral gap also controls the low part directly.

Uses [S3](#s3).

### S5

**A finite maximal lifetime is impossible and the same solution realizes the physical conclusion.**

If T_*<∞, the preceding estimate puts f=−B(u,u) in L²(0,T_*;H^(s−1)). M4.1 solves Stokes on the closed interval for this actual f and a. Linear uniqueness on shorter prefixes identifies its trajectory with u and supplies a strong H^s terminal trace. Restart the local construction at that trace. Matching traces cancel the joining boundary term in the weak derivative and the two finite Bochner budgets add, extending the same critical graph solution past T_*. Thus one global solution has the stated homogeneous action bound, positive-time ordinary smoothness and, for smooth-core data, smoothness up to the initial time by M3.1.

Uses [S4](#s4).

**Scope of the conclusion.** The derivation uses ν>0, real solenoidal finite-energy data (zero mean on the unit torus), and D‖a‖_(Ḣ^s)<ν. In dimension two D=0 admits every such L² datum. Uniqueness is asserted in the native critical graph class. The sufficient constant D for d>2 is separate from the periodic 3D CH01 constant C_NL. An exact strict GGH chart certificate additionally uses its registered representation adapter. The global homogeneous action bound and the finite-horizon inhomogeneous bound have different low-frequency dependence.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_8/D4-CRITICAL.txt) · [NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean#L18) · [periodicGalerkinTower_nonempty](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/GalerkinExistence.lean#L412) · [weighted_action_le_initial_energy](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/TwoDimensionalCoverage.lean#L18)

For related whole-space critical Sobolev theory, see [Khai and Tri, Journal of Mathematical Sciences, The University of Tokyo 23 (2016)](https://www.ms.u-tokyo.ac.jp/journal/abstract_e/jms230205_e.html).

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`FINITE_CRITICAL_NONLINEAR_BOUND`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNonlinear.lean#L56) (theorem). Uniform T³ finite-cutoff diagonal estimate |nonlinear power|≤C√E₁ E₃ for real solenoidal supported coefficients. It fixes a source example at s=1/2.
- [`projectedTransport_energy_zero`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/EnergyCancellation.lean#L130) (theorem). Exact finite-mode periodic projected-convection energy cancellation under the stated support, reality and solenoidal hypotheses.
- [`CRITICAL_DISSIPATION_BUDGET`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalDissipation.lean#L15) (theorem). Dimension-free scalar dissipative barrier: for continuous nonnegative energies and the stated differential inequality, A(t)+2(ν−C a₀)∫₀ᵗB≤a₀².
- [`GalerkinSolution.criticalEnergy_balance`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalEnergy.lean#L78) (theorem). Three-dimensional periodic cutoff energy derivative equals the viscous and nonlinear rate at the chosen index.
- [`criticalGalerkin_dissipation_budget`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataAX6Closure.lean#L53) (theorem). Three-dimensional cutoff dissipation bound with the strict smallness margin and source critical nonlinear constant.
- [`finite_weighted_fourier_interpolation`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L33) (theorem). Finite-index weighted Fourier Cauchy–Schwarz interpolation, with arbitrary nonnegative frequency weights.
- [`weighted_action_le_initial_energy`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/TwoDimensionalCoverage.lean#L18) (theorem). At every periodic 2D Galerkin cutoff/horizon bounds the square of the weighted coefficient charge over time by initial L² energy squared/(4ν), in the source conventions.

1. [S1](#s1). *Cutout input:* `FINITE_CRITICAL_NONLINEAR_BOUND`, `projectedTransport_energy_zero`. Calibrate against the three-dimensional cutoff estimate and periodic energy cancellation. For d>2 the dossier builds its own D² by a continuum or lattice convolution bound with ℓ=2π|·|, applies weighted Cauchy–Schwarz and pairs projected divergence with u. For d=2 use physical solenoidal energy cancellation to take D=0; no endpoint convolution integral is invoked.

2. [S2](#s2). *B-Tier deduction.* M4.1 and M4.2 supply bounded signed Q on Z_h=L⁴H^α with norm ≤D_inh e^ν ν^(−3/4) for h≤1. Absolute continuity makes the heat lift small and contracts its ball, so the resulting physical forcing is in L²H^(s−1). M3.1 applies to that graph solution; this step uses the mixed-domain analytic inputs.

3. [S3](#s3). *Cutout input:* `CRITICAL_DISSIPATION_BUDGET`, `GalerkinSolution.criticalEnergy_balance`, `criticalGalerkin_dissipation_budget`, `projectedTransport_energy_zero`. Test the smooth positive-time physical trajectory from S2 with u and (−Δ)^s u. Apply the scalar dissipative barrier after translating time to ε>0, with a₀=‖u(ε)‖Ḣˢ and the positive margin valid for sufficiently small ε; let ε↓0 by the strong trace and monotone integration. The periodic cutoff anchors illustrate the hypothesis verification; the scalar barrier with S1 in the actual domain gives ‖u(t)‖²Ḣˢ+2(ν−Dμ)∫‖u‖²Ḣˢ⁺¹≤μ².

4. [S4](#s4). *Cutout input:* `finite_weighted_fourier_interpolation`, `weighted_action_le_initial_energy`. Apply Fourier Cauchy–Schwarz after passing to the appropriate sum or integral, then integrate and use S3 to bound ∫‖u‖⁴Ḣᵅ. For inhomogeneous continuation add the finite-time L² contribution t‖a‖₂⁴. The 2D theorem provides an independently normalized lattice cutoff example; its constant is not substituted in this full physical estimate.

5. [S5](#s5). *B-Tier deduction.* Use S4 and M4.2 to control −B(u,u) through a hypothetical finite T*. The M4.1 closed-interval Stokes solution supplies a terminal H^s trace by agreement on all shorter prefixes. Restart S2 at that trace and glue the weak derivative across the matching endpoint, contradicting maximality. M3.1 gives positive-time regularity of this same solution.

**Target identity.** s=d/2−1, α=(d−1)/2, μ=‖a‖Ḣˢ, δ=ν−D_{d,Ω}μ>0 ⇒ ∫₀∞‖u(t)‖⁴Ḣᵅdt≤μ⁴/(2δ), with D_{2,Ω}=0 for the energy pairing.

**Closure.** The five-step global small-data implication follows on paper with M4.1/M4.2/M3.1. The ordinary local energy theorems are scoped examples, not all-dimensional critical well-posedness declarations. The D_{d,Ω} formula does not change the original CH01 constant. An exact strict chart still needs the representation adapter.

### Lean formalization plan

[Lean source for `Spine.Bridges.D4_CRITICAL`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D4_CRITICAL.lean) · conclusion `AttackOnStokes.Bridges.D4_CRITICAL.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) A calibrated homogeneous diagonal constant exists in each physical domain. | — |
| `step2` | [S2](#s2) Every finite-energy solenoidal datum in the stated class starts a unique local physical critical graph trajectory. | — |
| `step3` | [S3](#s3) The rough-data solution obeys both energy budgets throughout its maximal interval. | [S1](#s1), [S2](#s2) |
| `step4` | [S4](#s4) The homogeneous bound controls the inhomogeneous continuation criterion on every finite interval. | [S3](#s3) |
| `step5` | [S5](#s5) A finite maximal lifetime is impossible and the same solution realizes the physical conclusion. | [S4](#s4) |
<!-- end: local Lean endpoint chain -->

## Native closure

For every dimension $d\ge2$ and viscosity $\nu>0$, the declarations `D4_CRITICAL.registered_euclidean` and `D4_CRITICAL.registered_periodic` prove the critical extension on $\mathbb R^d$ and the mean-zero unit torus. The Fourier wavevector is $2\pi\xi$ for Lebesgue measure and $2\pi k$ for counting measure. Each domain uses its own kernel constant, with $D_2=0$ by energy cancellation. [Registered Lean endpoints](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/CriticalRegistered.lean)

Every admissible finite-energy solenoidal datum has a unique maximal critical trace. When $\delta=\nu-D_{d,\Omega}\|a\|_{\dot H^{d/2-1}}>0$, that trace is global, obeys the kinetic and critical energy bounds on every finite interval, and has quartic action at most $\|a\|_{\dot H^{d/2-1}}^4/(2\delta)$. The reconstructed real velocity and pressure are jointly smooth for $t>0$ and satisfy the ordinary incompressible momentum equation there. Both fields are smooth through $t=0$ for data in the dense all-orders core. The torus fields are invariant under integer translations and their zero modes vanish. [Classical solution](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/CriticalClassicalSolution.lean) · [Initial data](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/CriticalInitialData.lean)

The Spine package exports both declarations from `Spine.Bridges`. Native Lean 4.33.0 reports `propext`, `Classical.choice` and `Quot.sound` for each public endpoint. From `LeanCutout/CompilePackets/Spine`, the package build target is `lake build BridgeEndpoints`. [Package definition](../../LeanCutout/CompilePackets/Spine/lakefile.toml)
