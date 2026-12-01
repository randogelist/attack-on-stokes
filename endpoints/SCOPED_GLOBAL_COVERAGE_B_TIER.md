# Scoped global coverage and stability — B-Tier derivation

**Status:** B-Tier mathematical derivation on the existing native graph, response and representation architecture. Native Lean realization remains open. Base `bf39ea02118daa5256b1e3cbcf63bcac92dc1f4c`; observed provider `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted). Six additive support indices; the 48 canonical targets, M7/M8 and AB63 in general dimension remain unchanged.

## 1. Dimension two: direct critical-action closure

Use the calibrated inhomogeneous critical graph at s=d/2−1=0, α=1/2, d=2, Ω=T² (mean zero) or R². Let a∈L²_sigma. Existing M3.1 gives local graph existence, uniqueness, positive-time smoothing, and continuation if the critical L⁴H^α action stays finite at a finite maximal lifetime.

On any existing finite regular prefix the ordinary unforced energy equality is

$$
\|u(t)\|_2^2+2\nu\int_0^t\|\nabla u(r)\|_2^2dr=\|a\|_2^2.
$$

Derive on smooth positive-time intervals by the physical equation and integration by parts: divergence-free convection cancels and the Leray projection is orthogonal on L²; the Laplacian gives the negative gradient square. On R² use smooth spatial truncation or distributional integration by parts with sufficiently high Sobolev integrability; boundary terms vanish by integrability. Do not assume spatial compact support. Then let the starting time decrease to zero using the strong L² trace and monotone integrals. This is an actual native adapter obligation, not a new verification of the cited 3D source model.

Fourier Cauchy–Schwarz gives ||u||_{H^(1/2)}⁴≤||u||₂²||u||_{H¹}². Write M=||a||₂. The physical inhomogeneous norm satisfies ||u||_{H¹}²=||u||₂²+||∇u||₂². Therefore

$$
\boxed{\mathcal A_T(u)\le M^4(T+1/(2\nu)).}
$$

This bound holds for every shorter regular prefix. A finite maximal time would have finite action by the bound, contradicting M3.1 continuation. Hence every L²_sigma datum has one compatible global graph solution; smooth positive-time readout and exact representatives follow from M3.1 and R01/R02 with native M4.5 density. On mean-zero T² the homogeneous interpolation instead gives

$$
\boxed{\int_0^\infty\|u\|_{\dot H^{1/2}}^4dt\le M^4/(2\nu).}
$$

This is a scoped mathematical closure of the classical dimension-two coverage problem inside GGH, not a novel classical regularity result or a verified Lean endpoint.

## 2. Explicit dimension-two AB63 provider

In the inhomogeneous metric let D>0 be the product constant of M4.2. The exact graph norm and Section 1 give

$$
\|u\|_X^2\le B_T(a)=M^2+D^2\nu^{-1}(T+1/(2\nu))M^4.
$$

Put \(Z_{\max}(a)=D^4\nu^{-3}(T+1/(2\nu))M^4\). For the fixed AB59 observable W with multiplier (1+λ)^(-1) in d=2, its initial-coordinate contribution is ||a||_{H^(−1)}². For a≠0,

$$
q_W(a)=\frac{\langle u,Wu\rangle}{\|u\|_X^2}\ge\ell(a):=\frac{\|a\|_{H^{-1}}^2}{B_T(a)}>0.
$$

The function ell is continuous positive on the ambient nonzero L² data. From AB61 and tr u=a,

$$
|Dq_W(a)[a]|\le
2\frac{\|(W-q_WI)u\|\,\|R_uE a\|}{\|u\|_X^2}
\le2\|R_u\|,
$$

because 0≤W≤I and 0<q_W≤1 imply ||W−q_W I||≤1, and ||Ea||=M≤||u||_X. M4.2a bounds the inverse by 4 exp(νT+109 Zmax(a)). For the fixed AB62 positive φ, bounded below on every compact subinterval of (0,1], define

$$
\boxed{K(a)=\frac{8e^{\nu T+109Z_{\max}(a)}}{\inf_{q\in[\ell(a),1]}\phi(q)}.}
$$

For every already admitted nonzero a, the AB63 positive negative radial charge divided by φ(q_W(a)) is ≤K(a). The formula is defined on the entire nonzero ambient L² data, is finite and locally bounded since ell has a local positive lower bound and M is locally bounded. No continuity of φ at its tower jumps is required. This is an independent energy-controlled AB63 provider in d=2, not the reverse implication from full coverage. The d≥3 estimate is still open.

## 3. Homogeneous periodic response and global tube

On mean-zero T^d use physical λ(k)=(2π|k|)², s=d/2−1, α=s+1/2, and the actual homogeneous graph norm

$$
\|u\|_{X_T}^2=\|a\|_{\dot H^s}^2+\nu^{-1}\|u_t+\nu Au\|_{L^2\dot H^{s-1}}^2.
$$

Let D>0 now denote a **homogeneous** spatial product constant, which may be chosen using the inhomogeneous estimate and the equivalence on nonzero frequencies. Do not equate the two constants. The round-10 exact homogeneous Stokes identity gives c_T=ν^(−1/4), i.e. ||u||_{L⁴ dot H^α}≤ν^(−1/4)||u||_X, and κ=D/ν independently of T. The M4.2 finite causal-cell construction applies with these constants.

Repeat the M6 response energy calculation with A in place of I+A. For h=R_u e, y=||h||_{dot H^s}², z=||h||_{dot H^(s+1)}², U=||u||_{dot H^α}, G=||g||_{dot H^(s−1)}, the identity has dissipation z, without the −y term. Thus

$$
y'+\nu z\le216D^4\nu^{-3}U^4y+2\nu^{-1}G^2.
$$

Use the same bounded-frequency weak-energy justification, Young inequality, AC integrating factor and graph norm argument as M6. With Z_T=D⁴ν⁻³∫₀ᵀ U⁴,

$$
\boxed{\|R_u\|\le4e^{109Z_T(u)}}.
$$

In contrast with the inhomogeneous estimate there is no exp(νT) factor. Suppose a has a compatible global native graph trajectory u with finite total action Z∞. Each finite horizon then has inverse norm ≤4e^(109Z∞). For b=a+h and

$$
\|h\|_{\dot H^s}<r(a):=\frac{e^{-218Z_\infty}}{64\kappa},
$$

the exact quadratic perturbation equation w=R_uE h+R_uQ(w,w) has strict gauge 4κ||R_u||||R_u E h||<1 on every T. Existing fixed-point/response theory gives the same-datum hit at b and ||w_T||≤2||R_u E h||≤8e^(109Z∞)||h||. The bound is uniform in T. By native uniqueness all hits glue on overlapping horizons. Moreover

$$
\|U_T(b)\|_{L^4\dot H^\alpha}
\le\|U_\infty(a)\|_{L^4\dot H^\alpha}
+8\nu^{-1/4}e^{109Z_\infty(a)}\|b-a\|_{\dot H^s}.
$$

Taking increasing T proves finite total action of the perturbed trajectory. Hence the global finite-action admitted domain is open in the periodic critical data topology. Exact representatives use the already indexed native soundness/completeness and density; no global coverage premise.

## 4. Every periodic two-active-coordinate datum has finite total action

Let a∈dot H^s_sigma,0(T^d) be independent of all but two selected coordinate directions, allowing all d velocity components. Permute coordinates so these are x₁,x₂. On any existing local graph trajectory, spatial translation equivariance and uniqueness imply invariance in the inactive variables. The physical projected equation, or the pressure-form equation at positive times, then splits as

$$
\begin{aligned}
v_t-\nu\Delta_2v+(v\cdot\nabla_2)v+\nabla_2 p&=0,\quad\operatorname{div}_2v=0,\\
(w_j)_t-\nu\Delta_2w_j+v\cdot\nabla_2w_j&=0,\qquad j=3,\dots,d,
\end{aligned}
$$

where v=(u₁,u₂) and each w_j is a passive component. Fourier support is confined to the active plane; the unit transverse volume identifies the d-dimensional Sobolev norms with the corresponding two-dimensional component norms. The active trace is in L² and the restriction belongs to the actual 2D critical graph on each finite prefix by s≥0. Section 1 and native uniqueness therefore identify v with a global 2D trajectory. All passive means remain zero (divergence-free transport, periodic diffusion and the exact initial trace). For d=2 there are no passive components.

To handle the potentially high d-dimensional critical order, fix a time τ>0 strictly inside local existence. The native smoothing theorem gives smooth u(τ), including v(τ), w(τ). On any later horizon, restart the 2D active solution from v(τ). Its homogeneous 2D action is uniformly finite by Section 1. The homogeneous response bound in Section 3 and homogeneous bilinear constant κ₂ are independent of the later horizon. The M3.1 higher translation-derivative recurrence

$$
L_v\partial^\beta v
=E\partial^\beta v(\tau)+
\sum_{0<\gamma<\beta}{\beta\choose\gamma}
Q(\partial^\gamma v,\partial^{\beta-\gamma}v)
$$

(with componentwise subindices excluding 0 and β) gives by induction a finite horizon-independent X^0 bound for each derivative. The base bound is the trace plus the nonlinear forcing L² norm controlled by the active L⁴ action. The datum derivatives at τ are finite, and the recursion uses only lower derivative bounds and the uniform inverse. Applying the exact homogeneous Stokes identity to these derivatives, summing and using Poincare yields, for every integer m≥1,

$$
\sup_{t\ge\tau}\|v(t)\|_{H^{m+1}}^2+
\int_\tau^\infty\|v(t)\|_{H^{m+2}}^2dt<\infty.
$$

In particular V(t)=||v(t)||_{W^{m,∞}(T²)} is square-integrable by the strict two-dimensional Sobolev embedding H^(m+2)→W^(m,∞). This is not a claim that V itself is L¹.

On an existing smooth passive prefix let Y=Σ_{j=3}^dΣ_{|β|≤m}||∂^β w_j||₂². Differentiate the passive equation and pair with each derivative. The top transport term cancels, and each other Leibniz term has a derivative of v of order at most m and a derivative of w of order at most m. Thus

$$
Y'+2\nu\lambda_0Y\le C_{m,d}V(t)Y,\quad \lambda_0=(2\pi)^2,
$$

using Poincare on mean-zero passive components and their derivatives. Bound C V≤νλ0+C²V²/(4νλ0) and integrate:

$$
Y(t)\le Y(\tau)
\exp\left(-\nu\lambda_0(t-\tau)+
\frac{C_{m,d}^2}{4\nu\lambda_0}\int_\tau^t V(r)^2dr\right).
$$

The right side decays exponentially with a finite prefactor independent of the passive prefix. Choose integer m≥max(1,α). This yields an integrable L⁴H^m passive bound after τ. The active component's L⁴H^m bound follows from its bounded H^m norm and square-integrable H^m norm. The initial local prefix already has finite critical action. Thus no finite full d-dimensional maximal lifetime can occur by M3.1, and the full global trajectory has finite total homogeneous critical action.

This proves the scoped mathematical inclusion of the entire two-active-coordinate invariant critical subspace, and by Section 3 also an open global neighborhood around every one of its members. For d=3 this contains periodic 2D3C data in the matching critical trace class; it is not the historical broader rough L² NOH theorem. In pure R^d, a nonzero finite-energy field cannot be independent of a noncompact coordinate; no such nontrivial Euclidean lifting is claimed.

## 5. Periodic dimensions 2 through 4: a logarithmic survival threshold

For d≤4 the critical order s=d/2−1 satisfies 0≤s≤1. On mean-zero unit T^d,

$$
\|u\|_{\dot H^s}^2\le\lambda_0^{s-1}\|\nabla u\|_2^2,\qquad
\|u(t)\|_2^2\le e^{-2\nu\lambda_0 t}\|a\|_2^2.
$$

The first is the Fourier nonzero-mode comparison, the second is the ordinary energy equality and Poincare. Both hold on an existing actual regular prefix. The homogeneous small-data graph contraction is horizon-independent: if 4κ||b||_{dot H^s}<1, the abstract strict contraction gives a graph hit for every horizon at b, glued by uniqueness, with graph norm ≤2||b|| and finite total action by the homogeneous Stokes embedding. No external tail theorem is needed for this particular smaller contraction ball.

Let L=1/(νλ0) and T>L. For the last interval of length L in an existing prefix [0,T], the energy identity starting at T−L gives

$$
\frac1L\int_{T-L}^T\|u(t)\|_{\dot H^s}^2dt
\le\frac{\lambda_0^s}{2}\|a\|_2^2e^{-2\nu\lambda_0(T-L)}.
$$

Define log_+(x)=max(0,log x) for x>0 and log_+(0)=0, and set

$$
\boxed{T_{\rm cut}(a,\nu)=
\frac1{\nu\lambda_0}+
\frac1{2\nu\lambda_0}\log_+\left(
\frac{8D^2\lambda_0^s\|a\|_2^2}{\nu^2}
\right).}
$$

If the actual regular prefix exists through T>T_cut, the above average is strictly below (ν/(4D))². A time inside the interval therefore has small critical trace. Restart there using the uniform contraction and glue by native uniqueness on the common prefix. This gives a global trajectory at the same original datum; finite total action follows from the finite prefix and the finite-action small tail.

Consequently, in this periodic d≤4 scope, a global graph trajectory necessarily has finite total action (it supplies the required prefix). The converse is by definition and continuation; the global regular domain is open by Section 3. This is a survival-to-tail criterion only: it does not ensure the existence of the initial regular prefix. It is not the historical QFB cutoff, does not extrapolate QFB, and does not apply the inequality s≤1 in d≥5.

## 6. Explicit caloric shear centers and strict extension of CH01

For any d≥2, i≠j, N≥1, real A, let a=A e_j sin(2πN x_i) on the unit torus. It is real, mean-zero, solenoidal and has (a·∇)a=0. The exact trajectory is u(t)=e^(−νλt)a with λ=(2πN)², and convection vanishes at all times. Its total homogeneous critical action is

$$
\mathcal A_\infty(u)=\frac{\|a\|_{\dot H^\alpha}^4}{4\nu\lambda}
=\frac{\|a\|_{\dot H^s}^4}{4\nu},
$$

because α=s+1/2 and the field is supported on one pair of frequencies of length N. Section 3 gives the explicit neighborhood

$$
\boxed{B_{\dot H^s}\left(a,\frac{\nu}{64D}
\exp\left[-\frac{218}{4}\left(\frac{D\|a\|_{\dot H^s}}{\nu}\right)^4\right]\right)
\subseteq\mathcal G_\nu.}
$$

This radius is independent of N when the critical norm is fixed. The centers range over arbitrarily large critical norms. In dimension three, after the exact CH01 native adapters, choose a center beyond its original strict smallness radius (the source constant C_NL remains unchanged). It follows that

$$
H^{1/2}_{\sigma,0,\mathrm{small}}(\nu)\subsetneq\mathcal G_\nu^{(3)}.
$$

The global tube contains noninvariant perturbations as well. This does not imply density of globally regular data, an exhaustive characterization of GGH, or a uniform positive radius independent of amplitude.

## Additive supporting endpoint register

| Proposed index | Name | Scope |
| --- | --- | --- |
| M4.3a | `GGH_2D_GLOBAL_CRITICAL_ACTION` | Closes the dimension-two mathematical coverage route by an elementary critical-action bound; no new result in classical NSE literature is claimed. |
| EH05a | `GGH_2D_PRIME_OSGOOD_MAJORANT` | An independently data-controlled AB63 provider in d=2, not the circular reverse implication from already global coverage; not a provider in d≥3. |
| M4.4a | `GGH_PERIODIC_FINITE_ACTION_GLOBAL_TUBE` | Uniform-in-horizon global stability tube, stronger than the finite-horizon radius M5.2b; does not show that all global trajectories have finite action in arbitrary dimension. |
| M4.4b | `GGH_TWO_ACTIVE_COORDINATE_FINITE_ACTION` | All finite periodic dimensions, two active coordinates and arbitrary vector components, rough critical trace allowed. For d=3 it contains the usual 2D3C/NOH class in the matching critical trace scope; does not claim the historical rough L² NOH endpoint or a nontrivial invariant pure Euclidean finite-energy class. |
| M4.4c | `GGH_PERIODIC_DLE4_LOG_SURVIVAL_TAIL` | A survival-prefix to small-tail criterion, including d=4. Derived from Poincare energy and homogeneous critical contraction, separate from the original QFB formula; no extrapolation to d≥5 or Euclidean domains, no guarantee of surviving to T_cut. |
| M4.4d | `GGH_CALORIC_SHEAR_EXPLICIT_GLOBAL_TUBE` | Explicit frequency-independent stability radius in terms of the critical norm of the shear center; an unbounded family of open global admission neighborhoods, not a proof of density or arbitrary-data coverage. |

## Source and verification boundary

These are derived mathematical routes in the actual native graph architecture. The original safe-order metric, 48 canonical targets, AB indices, CH01 definition and all source-bound receipts are retained. The d=2 energy argument supplies a scoped provider, not a new all-dimensional AB63 result. The general native Fourier/Bochner/PDE calibration, exact Lean interfaces and authorized Netcup verification remain pending. No new Lean/Lake/kernel execution, provider adoption, hashing, certification or evidence promotion.

Pinned periodic source patterns (not new audited endpoints):

| File | Located declarations | Scope |
| --- | --- | --- |
| CriticalSmoothCancellation.lean | [`SingularClosure.critical_smooth_integral_inner_gradient_eq_zero`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothCancellation.lean#L17), [`SingularClosure.critical_smooth_integral_inner_convection_eq_zero`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothCancellation.lean#L66) | Periodic 3D cancellation model; new dimension-generic periodic and Euclidean integration-by-parts interfaces required. |
| CriticalSmoothEnergy.lean | [`SingularClosure.critical_smooth_energy_pairing`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothEnergy.lean#L178), [`SingularClosure.CRITICAL_SMOOTH_NSE_ENERGY_HAS_DERIV`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothEnergy.lean#L207), [`SingularClosure.CRITICAL_SMOOTH_NSE_ENERGY_IDENTITY`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothEnergy.lean#L216) | Existing positive-time smooth periodic energy identity model, not an already proved all-dimensional native adapter. |
| CriticalPeriodicIBP.lean | [`SingularClosure.critical_integral_real_directionalDerivative_eq_zero`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPeriodicIBP.lean#L20), [`SingularClosure.critical_integral_inner_laplacian_self`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPeriodicIBP.lean#L100) | Periodic integration-by-parts pattern; Euclidean boundary removal and general dimension still to formalize. |
| CriticalFourierInterpolation.lean | [`SingularClosure.finite_weighted_fourier_interpolation`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L33), [`SingularClosure.finite_weighted_fourier_interpolation_sqrt`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L52), [`SingularClosure.criticalEnergy_interpolation`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L87) | Finite Fourier interpolation pattern; actual full weighted L2 and time integration adapters pending. |

[Native response](M4_2_NATIVE_RESPONSE_B_TIER.md) · [Native regularity](M3_1_EXACT_GRAPH_REGULARITY_B_TIER.md) · [Action and frontier](M6_ACTION_FRONTIER_B_TIER.md) · [CH01](GGH_CHARACTERISATION.json) · [Machine-readable register](SCOPED_GLOBAL_COVERAGE_B_TIER.json)
