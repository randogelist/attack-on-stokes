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
