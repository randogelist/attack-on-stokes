# M3.1 — Exact graph regularity from translation symmetry

**B-Tier mathematical derivation; native formalization remains open.** Builds on M4.1 and M4.2; no all-data existence assertion. Base `c0f8f59ebc345752e8aa3f091745628f20fe9b24`; provider observed `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted).

## Exact target

Let d≥2, ν,T>0, Ω=T^d or R^d, s=d/2−1. Use real solenoidal inhomogeneous Sobolev spaces, mean zero on the torus. X_T^r is the actual H¹_t H^(r−1) ∩ L²_t H^(r+1) trajectory space with its calibrated Stokes-coordinate graph norm. Assume the native realizations of M4.1/M4.2. If F_T(u)=E_Ta for u∈X_T^s, a∈H^s, then the same u has strong trace a, solves ordinary pressure-form NSE with pressure p∈L²_t H^s, is unique in X_T^s, and is jointly smooth at positive times. For integer k≥0, a∈H^(s+k) implies u∈X_T^(s+k) and continuous H^(s+k) trace. For smooth-core a (periodic smooth, Euclidean H∞), the same u is smooth up to the initial time, one-sided at endpoints, and belongs to each required frozen safe-order graph. This is not a theorem that a graph hit exists for every a through T.

## M1 — Spatial translations, exact response derivatives

For h∈R^d use physical translation T_h z(x)=z(x+h), modulo the unit torus when periodic. Its Fourier multiplier exp(2πiξ·h) has unit modulus, preserves real conjugacy, transverse constraints and periodic zero mode. By dominated convergence it is strongly continuous on every weighted H^r and time L² space. On the exact Stokes coordinate space S_T u=(trace u,u_t+νAu), acting on both coordinates realizes an isometric strongly continuous action on X_T^r. Prove its equality with distributional translation first on dense regular inputs, then by completeness.

Translation commutes with the Stokes inverse, heat lift, trace, and physical projected convection (first on smooth inputs, then using product continuity). Thus F_T(T_hu)=T_hF_T(u) and T_hE_Ta=E_TT_ha.

If a∈H^(s+k), the orbit h↦T_ha is C^k into H^s by differentiating the phase multiplier. Weighted L² dominated convergence applies to the difference quotients with the available frequency moments and to derivative continuity. Since F_T is quadratic C∞ and DF_T(u)=L_u has a bounded two-sided inverse by M4.2, the Banach inverse function theorem gives a smooth local inverse G near F_T(u). For small h, strong continuity places T_hu in this branch, hence

$$
T_hu=G(E_TT_ha).
$$

Therefore the trajectory orbit is C^k into X_T^s, without assuming derivative regularity of u. Continuous inclusion into spacetime distributions identifies the graph derivatives at h=0 with the actual distributional spatial derivatives. In particular

$$
\boxed{\partial_j u=R_u E_T\partial_j a,\qquad
\|\partial_j u\|_{X_T^s}\le\Gamma_T(\|u\|_{X_T^s})\|\partial_j a\|_{H^s}.}
$$

For every multiindex |β|≤k, ∂^βu∈X_T^s. Sum the derivative-weighted Bochner norms, using equivalence of the sum of squared Fourier derivative weights up to k and (1+4π²|ξ|²)^k. Distributional time and space derivatives commute. This gives u∈L²H^(s+k+1), u_t∈L²H^(s+k−1), hence X_T^(s+k). M4.1 at that order gives a continuous high-order trace, agreeing with the original trace by lower-order continuity. For the homogeneous periodic adapter use matching equivalent weights and its own calibrated graph norm.

After existence of derivatives is justified, Leibniz gives the recursion for β≠0:

$$
L_u\partial^\beta u=E_T\partial^\beta a+
\sum_{\substack{\gamma\le\beta\\\gamma\ne0,\ \gamma\ne\beta}}
{\beta\choose\gamma}Q_T(\partial^\gamma u,\partial^{\beta-\gamma}u).
$$

The previous κ_T and Γ_T give recursive quantitative bounds. No formal differentiation is used as a substitute for derivative existence.

## M2 — Positive-time smoothing and safe-order persistence

Fix δ∈(0,T). Because u∈L²_tH^(s+1), a.e. time slice agrees with the continuous critical trace and belongs to H^(s+1). Choose τ₁∈(0,δ/2) with this property. Restrict the same trajectory to [τ₁,T]. Restriction of the actual weak derivative, Stokes trace and projected equation gives a graph hit with datum u(τ₁). Apply M1 with k=1. Choose further good times τ_j in the disjoint increasing intervals (δ(1−2^(−j+1)),δ(1−2^(−j))) using the preceding raised order. Then the same u has every Sobolev order on [δ,T]. Each desired finite order needs only finitely many restarts; no order-uniform bound is claimed.

For smooth-core a use M1 directly from zero for all k. Euclidean core means intersection of all H^r, as registered, not every smooth finite-energy function with uncontrolled derivatives. All frozen integer safe orders follow by Sobolev inclusions.

On a compact positive-time interval u is continuous into all H^r. Its actual weak time derivative equals −νAu−P div(u⊗u), which is continuous into each H^r by sufficiently high Sobolev multiplication and finite derivative loss. The Banach fundamental theorem of calculus yields C¹_tH^r; induction through the linear and bilinear right side yields C^m_tH^r for every m,r. Fourier moment L¹ estimates or Sobolev embedding give jointly continuous mixed space-time derivatives. Derivatives at closed interval endpoints are one-sided. For smooth-core data the same argument works from zero; rough data are not asserted initially smooth.

## M3 — Ordinary physical pressure and exact datum readout

Native calibration gives

$$
S_TF_T(u)=(u(0),u_t+\nu Au+\mathbb P\operatorname{div}(u\otimes u)).
$$

Hence F_T(u)=E_Ta gives the exact initial trace and projected unforced NSE. On solenoidal u, A=−Δ. The M4.2 product bound and time L⁴ interpolation give u_i u_j∈L²H^s. For ξ≠0 put

$$
\widehat p(t,\xi)=-
\sum_{i,j=1}^d\frac{\xi_i\xi_j}{|\xi|^2}\widehat{u_i u_j}(t,\xi).
$$

Choose zero at the periodic zero mode (mean-zero gauge) and at the Euclidean zero (a null point). These bounded measurable multipliers preserve reality and all weighted L² orders; p∈L²H^s. This avoids applying an unbounded Euclidean inverse Laplacian at low frequency. Fourier differentiation gives ∇p=−(I−P)div(u⊗u). Therefore in distributions

$$
\boxed{u_t-\nu\Delta u+(u\cdot\nabla)u+\nabla p=0,\quad
\operatorname{div}u=0,\quad u(0)=a.}
$$

On positive compact intervals the bounded pressure multiplier and high-order temporal Sobolev regularity yield a jointly smooth pressure representative in the chosen gauge. The velocity is unique in the critical graph class by M4.2 midpoint identity, not necessarily among arbitrary weak solutions. For fixed velocity the pressure is unique in this gauge and integrability class.

R01 gives an exact abstract graph hit for any admitted representative. With native calibration apply M1–M3 to a=readout(w); the actual regular solution uses exactly that datum. Reference density and R02 are needed for representation completeness, not for soundness of an already admitted hit.

## Derived M4.3/M4.4 support: short-time existence and continuation

Let α=s+1/2 and Z_h=L⁴(0,h;H^α_σ). The spatial product and actual Stokes inverse extend Q_h to Z_h×Z_h→Z_h with bound b_h=D_d e^(νh)ν^(−3/4). For h≤1, b_h≤b_1. For arbitrary a∈H^s, E_1a∈Z_1, so absolute continuity and exact heat restriction imply ||E_ha||_Z→0 as h↓0. Choose h with 4b_1||E_ha||_Z<1. The map z↦E_ha+Q_h(z,z) is a contraction on the radius 2||E_ha|| ball (zero datum separately); its fixed point is the Stokes lift of an L²H^(s−1) forcing plus the datum, hence belongs to X_h^s with actual trace. M4.2 gives uniqueness in the graph class. No smallness on the arbitrary initial norm is required for this local construction.

At finite maximal lifetime T_* in the native graph class, suppose

$$
\int_0^{T_*}\|u(t)\|_{H^\alpha}^4dt<\infty.
$$

Then f=−B(u,u) belongs to L²(0,T_*;H^(s−1)), using the compatible trajectory on a countable exhaustion of shorter horizons. Solve the actual linear Stokes problem on [0,T_*] with a and this known forcing. Its restrictions agree with u by linear uniqueness. This supplies the same trajectory's strong critical trace at T_*. Apply the short-time contraction at that trace and glue: equal trace removes the jump in the distributional time derivative, and the graph Bochner norms sum on the two subintervals. This contradicts maximality. Thus a finite maximal lifetime forces divergent L⁴ critical action. It is not a proof that this action remains finite for arbitrary data.

For M4.4/M3.2, any cofinal family of graph hits at the same datum agrees on overlaps by actual restriction uniqueness; countable exhaustion yields one global trajectory and consistent pressure gauges. Cofinal availability itself remains open. No extrapolation of QFB.

## Boundary and source support

The quantitative critical graph metric is not silently identified with the frozen safe-order intersection metric, nor are their adjoints or Gram floors transferred. Native M4.1/M4.2 realizations, translation and pressure interfaces, exact Lean statements and authorized Netcup verification remain pending. AB63, GGH_C, GGH_O and arbitrary-data all-horizon coverage remain open. No change to canonical targets or evidence.

Historical abstract support at exact work-test source `bf74ecb0636edbbbac47e8626a85629649b7c3ab`, run [46620944769](https://github.com/randogelist/attack-on-stokes/actions/runs/46620944769):

- [`AttackOnStokes.criticalDuhamelGraph_add`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L84) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.criticalResponse_fixedPoint`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L15) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73) — DESIGNATED_AXIOM_AUDIT_WORK_PASS
- [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548) — MODULE_COMPILE_PASS_ONLY
- [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419) — MODULE_COMPILE_PASS_ONLY

Pinned external anchors (source inspection only):

| File | Located source names | Scope |
| --- | --- | --- |
| ContDiff.lean | [`ContDiffAt.toOpenPartialHomeomorph`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L31), [`ContDiffAt.localInverse`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L55), [`ContDiffAt.localInverse_apply_image`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L59), [`ContDiffAt.to_localInverse`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L66) | Construct continuous linear equivalence from two-sided response laws; prove local smooth inverse. |
| FDeriv.lean | [`HasStrictFDerivAt.eventually_left_inverse`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean#L156), [`HasStrictFDerivAt.eventually_right_inverse`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean#L165), [`HasStrictFDerivAt.localInverse_continuousAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean#L169), [`HasStrictFDerivAt.localInverse_unique`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean#L177) | Local inverse laws; full imported types still need verification. |
| FourierTransform.lean | [`fourierIntegral_comp_add_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/FourierTransform.lean#L107) | Translation character identity; extend to weighted L2 and distributions. |
| AddCircleMulti.lean | [`mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L49), [`mFourier_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L66), [`mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L247), [`mFourierCoeff_eq_integral`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L251), [`hasSum_sq_mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L301) | Periodic character, integral coefficient, Parseval and exact normalization. |
| FourierTransformDeriv.lean | [`hasDerivAt_fourierChar`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/FourierTransformDeriv.lean#L99), [`hasFDerivAt_fourierChar_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/FourierTransformDeriv.lean#L171), [`contDiff_fourierIntegral`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/FourierTransformDeriv.lean#L507) | Fourier character differentiation and regularity from moments; weighted-L2 orbit still needs proof. |
| Sobolev.lean | [`MemSobolev.fourier_memL1`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L241), [`MemSobolev.lineDerivOp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L316), [`MemSobolev.laplacian`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L344) | Physical Sobolev derivative and L1 Fourier support. |
| InfiniteFourierPressure.lean | [`infinitePressureCoefficient_zero`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InfiniteFourierPressure.lean#L82), [`infinitePressureCoefficient_reality`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InfiniteFourierPressure.lean#L102), [`infiniteTransportPressure_contDiff`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InfiniteFourierPressure.lean#L112), [`infiniteTransportPressure_meanZero`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InfiniteFourierPressure.lean#L121), [`infiniteTransportPressure_recovery`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InfiniteFourierPressure.lean#L158) | Concrete periodic 3D pressure pattern, not a dimension-generic theorem. |
| CriticalPositiveFlow.lean | [`CriticalPositiveSobolevFlow.velocity_spacetime_smooth`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean#L55), [`CriticalPositiveSobolevFlow.pressure_spacetime_smooth`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean#L60), [`CriticalPositiveSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean#L80), [`CriticalPositiveSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean#L91) | Existing periodic 3D physical readout model; native adapters separate. |
| CriticalPositiveSpacetime.lean | [`critical_positiveCurve_spacetime_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveSpacetime.lean#L21) | Concrete temporal Sobolev-to-spacetime smoothness model. |

[Native Stokes round 11](WR05C_ALL_DIMENSIONAL_LINEAR_INDEX.md) · [M4.2 derivation](M4_2_NATIVE_RESPONSE_B_TIER.md) · [Machine-readable M3.1 record](M3_1_EXACT_GRAPH_REGULARITY_B_TIER.json)
