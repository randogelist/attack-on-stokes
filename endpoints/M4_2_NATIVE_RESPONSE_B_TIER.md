# M4.2 — Native Duhamel response, B-Tier derivation

**Status:** reviewed mathematical derivation on top of existing endpoints and the native Stokes construction plan. No new Lean verification. M4.1 remains a native formal prerequisite. The project macro goal, 48 construction targets and all source-bound evidence are unchanged.

Base: `247116ca1aa27a377e41be5aac202c9f2af2fff7`. Provider observed: `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted).

## Exact theorem candidate

Let d≥2, ν,T>0, Ω=T^d or R^d, s=d/2−1. Use real solenoidal inhomogeneous physical Sobolev spaces, mean zero on the torus. Let A=−PΔ and S_T u=(u(0),u_t+νAu) be the actual native Stokes-coordinate isomorphism of M4.1 with the graph norm

$$
\|u\|_X^2=\|u(0)\|_{H^s}^2+\nu^{-1}\|u_t+\nu Au\|_{L^2H^{s-1}}^2.
$$

Put \(B_{\rm sym}(u,v)=\frac12\mathbb P\operatorname{div}(u\otimes v+v\otimes u)\), with tensor convention fixed so divergence gives convection for solenoidal inputs. Set \(Q(u,v)=-S_T^{-1}(0,B_{\rm sym}(u,v))\), \(F(u)=u-Q(u,u)\), and \(L_u=DF(u)=I-Q(u,\cdot)-Q(\cdot,u)\).

The candidate establishes a continuous symmetric bilinear Q and the following two-sided response:

$$
\boxed{\|Q\|\le\kappa_T=\frac{D_d e^{2\nu T}}{\nu},\qquad
\forall u\in X:\ L_u:X\xrightarrow{\sim}X.}
$$

For every R≥0, define

$$
m(R)=\max\{1,\lceil(4\kappa_T R)^4\rceil\},\qquad
\Gamma_T(R)=2\sum_{j=0}^{m(R)}(1+4\kappa_T R)^j.
$$

Then \(\|L_u^{-1}\|\le\Gamma_T(R)\) whenever \(\|u\|\le R\). D_d>0 is a nonoptimal spatial product constant, which may be chosen common for the two fixed domains in dimension d. No smallness on u, no global nonlinear existence premise, and no global nonlinear surjectivity conclusion.

## M1 — Critical spatial product and graph operator

### 1. Inhomogeneous Fourier annuli

Use disjoint projections P_j, with low block |ξ|<2 and dyadic annuli 2^j≤|ξ|<2^{j+1}, j≥1. On the torus replace integrals in frequency by sums over lattice points. The weight is w(ξ)=1+4π²|ξ|², with equivalent dyadic H^r norm for fixed r. Start with finite spectral truncations. Put α=(d−1)/2=s+1/2, f_j=P_j f, g_k=P_k g, a_j=2^{αj}||f_j||₂ and b_k=2^{αk}||g_k||₂. The weighted ℓ² norms are equivalent to the H^α norms.

Bernstein via Fourier L¹ and shell volume/cardinality gives ||f_j||∞≤C 2^{dj/2}||f_j||₂, including the low block with a finite constant. Hence for k≥3,

$$
\Big\|\sum_{j\le k-3}f_j\Big\|_\infty
\le C\sum_{j\le k-3}2^{j/2}a_j
\le C'2^{k/2}\|a\|_{\ell^2}.
$$

The low-high product with g_k has output shell index within a fixed bounded distance of k. Thus

$$
2^{sk}\Big\|\Big(\sum_{j\le k-3}f_j\Big)g_k\Big\|_2
\le C\,2^{(s+1/2-\alpha)k}\|a\|_2 b_k
=C\|a\|_2 b_k.
$$

Use the finite output overlap and ℓ² summation. The high-low part is the same argument with roles reversed.

### 2. Comparable high-high inputs, including d=2

If |j−k|≤2, output shell ℓ obeys ℓ≤k+C₀. Fourier convolution is pointwise bounded by ||f_j||₂||g_k||₂ by Cauchy–Schwarz. This gives

$$
2^{s\ell}\|P_\ell(f_jg_k)\|_2
\le C2^{(s+d/2)\ell-\alpha(j+k)}a_j b_k
\le C'2^{(d-1)(\ell-k)}a_j b_k .
$$

Indeed s+d/2=d−1=2α. Define c_k=b_k Σ_{|j−k|≤2}a_j (zero outside nonnegative indices). Then ||c||₂≤||c||₁≤5||a||₂||b||₂ by Cauchy–Schwarz. The kernel 2^{−(d−1)r}1_{r≥−C₀} is ℓ¹ since d≥2. Discrete Young gives the ℓ² output bound. This includes the n=2 critical endpoint without invoking a divergent all-frequency weighted convolution integral.

Combine all three pieces to obtain

$$
\boxed{\|fg\|_{H^s}\le C_d\|f\|_{H^\alpha}\|g\|_{H^\alpha}.}
$$

For actual Fourier-truncated functions, the inverse Fourier representative and product-convolution identity follow from Fourier L¹∩L² approximation; for the full extension use the bilinear difference bound and completeness. The limit agrees with the physical product in distributions: H^α convergence implies L² convergence and products converge locally (indeed globally in L¹) by Cauchy–Schwarz. On both domains fix Fourier normalization and prove support/measure estimates before the formal application. The finite componentwise tensor constants are absorbed in D_d. Since derivative maps H^s to H^(s−1), the Leray symbol is a contraction in the same weighted spaces and divergence-free inputs identify divergence form with convection, we get

$$
\|B_{\rm sym}(u,v)\|_{H^{s-1}}\le D_d\|u\|_{H^\alpha}\|v\|_{H^\alpha}.
$$

The projection and divergence preserve reality and solenoidality of the output; the zero Fourier coefficient of a periodic divergence is zero. For rough inputs this is the distributional identity, not a claim of pointwise differentiability.

### 3. Time interpolation and signed Q

Weighted Fourier Cauchy–Schwarz gives ||u(t)||_{H^α}²≤||u(t)||_{H^s}||u(t)||_{H^(s+1)}. Round 11 gives sup||u||_{H^s}²≤e^(2νT)||u||_X² and ν||u||²_{L²H^(s+1)}≤e^(2νT)||u||_X². Thus

$$
\|u\|_{L^4H^\alpha}\le c_T\|u\|_X,\qquad c_T=e^{\nu T}\nu^{-1/4}.
$$

The continuous spatial product is strongly measurable on strongly measurable inputs. Time Hölder gives B_sym(u,v)∈L²H^(s−1). The Stokes graph isometry gives ||Q(u,v)||_X=ν^(-1/2)||B_sym(u,v)||_L²≤κ_T||u||||v||, where κ_T=D_dν^(-1/2)c_T². The sign is essential: S_TF(u)=(u(0),u_t+νAu+B(u,u)) is the ordinary projected native graph. Its unforced axis is E(a)=S_T⁻¹(a,0).

## M2 — Native orthogonal causal cuts

Fix u∈X, K_u=Q(u,·)+Q(·,u). For a finite partition 0=t₀<...<t_m=T with cells I_j=(t_{j−1},t_j), endpoints have time measure zero. On Stokes coordinates define

$$
P_0=0,\quad P_1=S_T^{-1}(a,0),\quad
P_{j+1}x=S_T^{-1}(a,\mathbf1_{(0,t_j)}f_x),\qquad S_Tx=(a,f_x).
$$

The notation P₁ means the operator x↦S_T⁻¹(a,0), not a fixed vector. P_{m+1}=I. Differences E_i=P_{i+1}−P_i are mutually orthogonal in the weighted graph norm (initial block plus time-cell forcing blocks). Hence nested prefix laws and exact squared-norm splits hold.

Causality: x and P_{j+1}x have the same initial datum and forcing through t_j; native Stokes uniqueness on that prefix implies equality of actual trajectories there. Thus K_u x and K_u P_{j+1}x have identical forcing on the prefix and zero trace, so P_{j+1}K_u=P_{j+1}K_uP_{j+1}. The zero and initial-only cuts also satisfy this (K_u has zero trace).

For a forcing cell block h=E_i x, h vanishes before the cell and has zero trace at its left endpoint; its local graph norm equals its full graph norm, since the forcing is supported on that cell and the initial trace is zero. Apply the local Stokes estimate on the cell (length≤T). Then

$$
\|E_i K_u E_i x\|_X
\le 2D_d\nu^{-1/2}\|u\|_{L^4(I_i;H^\alpha)}
               \|h\|_{L^4(I_i;H^\alpha)}
\le b_T\|u\|_{L^4(I_i;H^\alpha)}\|E_i x\|_X,
$$

where b_T=2D_dν^(-1/2)c_T. The initial block has diagonal zero.

Partition using the continuous nondecreasing cumulative integral of ||u(t)||_{H^α}⁴, with m=max(1,ceil((2b_T)^4∫||u||_{H^α}⁴)) and equal action cells when the total action is positive. If total action is zero use one cell. Intermediate distinct positive action levels admit strictly increasing cut times; endpoints 0,T can be fixed. Each cell has b_T||u||_{L4(I_i)}≤1/2. If ||u||≤R, then m≤m(R) since 2b_T c_T=4κ_T.

This supplies all fields of GGHOrthogonalCausalCuts: count m+1, zero/full, nesting, energy split, prefix causality, local smallness. Native time restriction and graph-coordinate CLM implementation remain formal obligations.

## M3 — Existing inverse assembly, quantitative bound and consequences

Set Δ=Σ_i E_i K_u E_i, V=K_u−Δ. Orthogonality yields ||Δ||≤1/2; V is strictly advancing across the prefix cuts. The existing GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS constructs this decomposition, and GGH_FINITE_CELL_INVERSE gives a two-sided inverse with bound 2*gghCellGain(2||V||,count).

Explicitly S=(I−Δ)⁻¹ has ||S||≤2 and SV is nilpotent of index at most N=m+1 by strict advancement. Factoring I−K_u=(I−Δ)(I−SV) gives

$$
L_u^{-1}=\left(\sum_{j=0}^{N-1}(SV)^j\right)S.
$$

With ||K_u||≤2κ_T R, ||V||≤2κ_T R+1/2. Therefore

$$
\boxed{\|L_u^{-1}\|\le 2\sum_{j=0}^{m(R)}(1+4\kappa_T R)^j.}
$$

No global contraction of K_u was used.

### Exact midpoint identity: bounded-layer uniqueness

By bilinearity (even without symmetry),

$$
F(u)-F(v)=L_{(u+v)/2}(u-v).
$$

This immediately implies global injectivity of F on X, hence uniqueness for any actual finite-horizon graph equation in this class, including the forced graph. If ||u||,||v||≤R,

$$
\boxed{\|u-v\|\le\Gamma_T(R)\|F(u)-F(v)\|.}
$$

The Banach inverse function theorem applies because F is a continuous quadratic map and every derivative is an isomorphism. Its image is open and F is a smooth bijection with smooth inverse onto that image. No global surjectivity is inferred.

If F(u_n)→y and sup||u_n||≤R, the estimate gives a Cauchy sequence, hence an actual u in the complete graph with F(u)=y and ||u||≤R. Consequently F maps each closed graph ball to a closed subset of X (not necessarily an open subset). On the unforced axis, D_T={a:E(a)∈F(X)} is open in H^s, and graph-regular solution readout is locally smooth in its graph topology. For a finite-horizon datum boundary point outside D_T, any sequence of admitted data tending to it must have witness norms tending to infinity (otherwise a bounded subsequence contradicts closure).

At zero, existing criticalResponse_fixedPoint yields admission when κ_T||a||<1/4, using ||E(a)||=||a||. This is a separate sufficient ball, not a replacement of the frozen SmallH12 radius. Full M4.3 requires native regularity/readout and the declared topology.

### Representation consequence: exact datum, not fallback

Take a known graph hit F(u)=E(a). With M4.5 actual smooth-reference density choose v smooth close to u. On a bounded ball around u let β_v=κ_T||L_v⁻¹||≤κ_TΓ_T(||u||+1). The exact quadratic remainder gives

$$
\|L_v^{-1}(E(a)-F(v))\|
\le\|u-v\|+\beta_v\|u-v\|^2.
$$

For β_v||u−v||<1/8 the strict gauge is less than 9/16<1. Set ξ=a−trace(v). This yields an exact readout representative, using existing GGH_REGULAR_REPRESENTATION_APPROX and GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY; R01 gives converse soundness and R03 quotient by equal trace. In particular with the same global SmallH12 source solution on each finite periodic horizon and the matching homogeneous native adapters, CH01 covers the original strict source ball, not merely the smaller zero-reference ball. Native smoothness and pressure calibration beyond projected graph equality remain M3 obligations.

### Safe Sobolev and homogeneous periodic adapters

For frozen integer s>d/2+1, the standard Fourier H^s algebra estimate follows from L¹ Fourier control via Cauchy–Schwarz (integrability/summability of w^(−s)) and weighted convolution Young; H^(s+1/2) embeds in H^s. This supplies the same response/cell argument with a safe-order constant. For homogeneous mean-zero periodic spaces the corresponding product estimate follows by the nonzero-mode norm equivalence, with a matching constant; the round 10 exact homogeneous Stokes estimate permits c_T=ν^(−1/4), κ_T=D_d/ν with D_d chosen for that calibration.

The frozen root uses the original intersection Hilbert norm and unweighted Y. The graph pullback norm is only equivalent to that metric. Writing the original native graph N=S_TF gives DN(u)=S_TL_u and inverse L_u⁻¹S_T⁻¹ as bounded maps after norm calibration. Adjoints, normal flows, Gram spectra and coercivity certificates are not identical between metrics and must not be silently transferred.

## Remaining closure boundary

M4.1 actual native realization, M4.2 Fourier product/Bochner CLM/causal cuts, M4.5 native density, exact Lean types and scoped proof and axiom evidence from an authorized run at the exact source revision are still pending. The mathematical derivation does not establish that graph witnesses stay bounded as target data range through an arbitrary ray, nor that certificate-time normal-flow orbits stay bounded. AB63, universal smooth admission, GGH_C, GGH_O and all-time native closure remain open. No existence of an actual singular datum follows from the escape implication.

## Historical source support

- [`AttackOnStokes.criticalDuhamelGraph_add`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L84) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.criticalResponse_fixedPoint`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L15) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.criticalResponse_targetHit`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L93) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.gghCellGain`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L500) — COMPILED_DEFINITION_SUPPORT
- [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L625) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGHOrthogonalCausalCuts`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L672) — COMPILED_STRUCTURE_SUPPORT
- [`AttackOnStokes.GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L811) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866) — MODULE_COMPILE_PASS_ONLY

These classifications belong to historical exact work-test source `bf74ecb0636edbbbac47e8626a85629649b7c3ab` and [run 46620944769](https://github.com/randogelist/attack-on-stokes/actions/runs/46620944769), not to a newly verified native theorem. Abstract inverse/cut helpers were compiled but not individually designated for theorem-level audit.

[Round 10 periodic dossier](WR05C_PERIODIC_NATIVE_INDEX.md) · [Round 11 all-dimensional dossier](WR05C_ALL_DIMENSIONAL_LINEAR_INDEX.md) · [Machine-readable derivation](M4_2_NATIVE_RESPONSE_B_TIER.json)
