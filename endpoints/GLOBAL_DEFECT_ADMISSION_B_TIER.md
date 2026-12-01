# Global perturbative admission and finite-reference certificates — B-Tier

> **Full Methboke submodule lookup (batch 28).** Remaining Methboke source references resolve to the exact pinned checkout paths recorded in [METHBOKE_SUBMODULES.json](../LeanCutout/METHBOKE_SUBMODULES.json) and the associated machine-readable endpoint index. The primary snapshot is `LeanCutout/MethbokeFull/` at `fb78468d9a9e3b6586b06b3461d485a4127a37e3`; the historical snapshot used for the four older entries is `LeanCutout/MethbokeHistorical/5a44e985c15a302110fd91d064431f1183e55857/`. The original pinned GitHub source URLs remain clickable browser references, since a gitlink is not a regular superproject source directory. No cross-revision equivalence or new proof evidence is asserted.


**Status:** reviewed mathematical derivation, native formalization open. Builds on the actual finite-horizon native Stokes graph, M4.2 product/response, M3.1 smoothing/continuation, M6 action and previous scoped periodic coverage. Base `1e1701af2d0b70a233f6ff9b6f9a19bcc7c38f82`; provider observed `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted). Seven supporting subindices, 48 canonical construction targets unchanged.

## 1. Homogeneous estimates on actual finite-energy trajectories (M4.2b)

Let d≥2, ν>0, Ω=unit T^d or R^d, s=d/2−1, α=s+1/2. All data are in the actual finite-energy H^s_sigma class (mean zero on the torus). Use the physical Fourier eigenvalue λ(ξ)=4π²|ξ|², homogeneous weighted norm squared ∫λ^r |hat f|² (or nonzero lattice sum), A=−PΔ. On real solenoidal fields A=−Δ. In Euclidean space we use homogeneous seminorm estimates on actual finite-energy inhomogeneous paths; we do **not** assert an onto pure homogeneous Euclidean trajectory Hilbert realization or infer L² from a homogeneous norm.

The critical product constant D=D_d>0 below refers to the **homogeneous** symmetric projected divergence-form product

$$
\boxed{\|\mathcal B_{\rm sym}(f,g)\|_{\dot H^{s-1}}
\le D\|f\|_{\dot H^\alpha}\|g\|_{\dot H^\alpha}.}
$$

To obtain the Euclidean homogeneous estimate, refine the M4.2 dyadic proof with shells j∈Z, rather than a lowest inhomogeneous block. Start with finite ranges of symmetric frequency annuli away from zero. For f_j,g_k set a_j=2^(αj)||f_j||₂, b_k=2^(αk)||g_k||₂; the ℓ² norms are equivalent to the corresponding homogeneous α-norms. Bernstein via inverse Fourier L¹ gives ||f_j||∞≤C 2^(dj/2)||f_j||₂. The low-high sum for j≤k−3 is bounded by

$$
\sum_{j\le k-3}2^{j/2}a_j\le C2^{k/2}\|a\|_{\ell^2}.
$$

The geometric sum converges also as j→−∞. Output is within a bounded shell distance of k, and s+1/2−α=0; hence the weighted ℓ² low-high bound is C||a||₂||b||₂. Interchange f and g for high-low.

For comparable inputs |j−k|≤2, output shell ℓ≤k+C₀, and Fourier convolution Cauchy–Schwarz plus shell volume gives

$$
2^{s\ell}\|P_\ell(f_jg_k)\|_2
\le C\,2^{(d-1)(\ell-k)}a_j b_k.
$$

The kernel in k−ℓ is summable because d≥2, including d=2; c_k=b_kΣ_{|j−k|≤2}a_j has ℓ¹ norm ≤5||a||₂||b||₂ and hence ℓ² bounded. Discrete Young and finite shell overlap prove the homogeneous H^α×H^α→dot H^s product bound. On T^d use the nonzero lattice and the same estimates with finitely many low shells absent; the possible mean of the product is killed by divergence. Physical differentiation maps the tensor output to dot H^(s−1), and the actual Leray symbol is contractive at each nonzero frequency and preserves reality. Absorb the finite tensor/component constants in D.

For full actual H^α inputs, approximate by symmetric two-sided frequency truncation in both L² and homogeneous norms. Products converge in L¹ by Cauchy–Schwarz and in the homogeneous estimate by bilinear differences. Identify the limits distributionally, or first on each output annulus away from zero; the Fourier of the physical L¹ difference converges uniformly and the weighted norm limit agrees there. No Euclidean pointwise evaluation of arbitrary L² Fourier representatives is used. At d=2, dot H^(−1) is applied to projected divergences and other forcing terms with explicit finite norm; do not assume arbitrary inhomogeneous H^(−1) forcing has this property.

The weighted pivot identity needed below is

$$
\frac{d}{dt}\|w\|_{\dot H^s}^2
=2\operatorname{Re}\langle w_t,Aw\rangle_{\dot H^{s-1}}
$$

a.e. on an actual finite-horizon inhomogeneous graph path w with w_t∈L² dot H^(s−1). To prove it, cut to symmetric bounded annuli away from zero (finite periodic modes are a special case). Each bounded-band path has a Hilbert AC primitive with its actual weak time derivative, and differentiation of its weighted norm square is valid. Remove cuts in the integrated identity by L² convergence of the two pairing factors and strong H^s traces (uniform homogeneous trace convergence also follows from compactness of the continuous trajectory range on each finite interval). Thus the homogeneous squared norm is AC. No inverse at zero frequency is assumed.

In particular for a linear difference path satisfying w_t+νAw=f with finite homogeneous forcing norm,

$$
\|w(t)\|_{\dot H^s}^2+\nu\int_0^t\|w\|_{\dot H^{s+1}}^2
\le\|w(0)\|_{\dot H^s}^2+
\nu^{-1}\int_0^t\|f\|_{\dot H^{s-1}}^2.
$$

This is Young's inequality applied to the actual pivot identity, not a general pure homogeneous onto-graph theorem. Fourier Cauchy–Schwarz gives ||w||_(dot H^α)^4≤||w||_(dot H^s)^2||w||_(dot H^(s+1))².

## 2. Global reference-defect theorem (M4.4f)

Let v be a real solenoidal reference, with compatible membership in the actual inhomogeneous X_T^s on every finite horizon, periodic mean zero, not assumed to solve NSE. Its projected defect is

$$
\mathcal R_v=v_t+\nu Av+\mathcal B_{\rm sym}(v,v).
$$

Assume

$$
Z_v=\frac{D^4}{\nu^3}\int_0^\infty\|v\|_{\dot H^\alpha}^4<\infty,\qquad
\mathfrak E_v(b)=\|b-v(0)\|_{\dot H^s}^2+
\frac2\nu\int_0^\infty\|\mathcal R_v\|_{\dot H^{s-1}}^2<\infty.
$$

For the unforced target datum b∈H^s_sigma, existing M3.1 local existence supplies an actual native solution u on its maximal regular lifetime. On a common finite prefix set w=u−v. Its exact equation is

$$
w_t+\nu Aw+2\mathcal B_{\rm sym}(v,w)+\mathcal B_{\rm sym}(w,w)=-\mathcal R_v.
$$

This identity gives w_t∈L² dot H^(s−1) on every existing finite prefix: the Stokes term has that regularity by actual graph membership, nonlinear terms by the homogeneous product and time interpolation, and the defect by assumption. Apply the pivot identity from Section 1. Put y=||w||_(dot H^s)², z=||w||_(dot H^(s+1))², V=||v||_(dot H^α), G=||R_v||_(dot H^(s−1)). Then

$$
y'+2\nu z\le4D V y^{1/4}z^{3/4}
+2D y^{1/2}z+2Gz^{1/2}.
$$

Young's inequality yields 4D V y^(1/4)z^(3/4)≤(ν/2)z+216D⁴ν⁻³V⁴y (maximize C z^(3/4)−(ν/2)z, or apply the M6 bound). Also 2G√z≤(ν/2)z+2G²/ν. While √y≤ν/(4D), the self-interaction is bounded by (ν/2)z. Therefore on this stopped layer,

$$
\boxed{y'+\tfrac{\nu}{2}z\le216D^4\nu^{-3}V^4 y+2\nu^{-1}G^2.}
$$

The scalar AC integrating-factor inequality gives

$$
y(t)+\tfrac{\nu}{2}\int_0^t z(r)dr\le e^{216Z_v}\mathfrak E_v(b).
$$

If

$$
\boxed{\frac{16D^2}{\nu^2}\mathfrak E_v(b)e^{216Z_v}<1,}
$$

the right side is strictly below ν²/(16D²); the strong critical trace and the first-exit argument exclude reaching the stopped-layer boundary on any existing prefix. In particular

$$
\int_0^T\|w\|_{\dot H^\alpha}^4
\le \sup_{t\le T} y(t)\int_0^T z
\le\frac2\nu e^{432Z_v}\mathfrak E_v(b)^2
$$

for every existing prefix. By the L⁴ triangle inequality, u has uniformly bounded homogeneous critical action there.

For Euclidean low frequencies use the ordinary unforced L² energy equality for the **actual target u**. It follows by smoothing on positive times, divergence-free cancellation, integration by parts and the exact strong L² trace, as in the previous d=2 derivation (the energy identity itself holds in all dimensions here). Thus sup||u||₂≤||b||₂. Since (1+λ)^α≤C_α(1+λ^α),

$$
\int_0^T\|u\|_{H^\alpha}^4
\le C_\alpha\left(T\|b\|_2^4+
\int_0^T\|u\|_{\dot H^\alpha}^4\right).
$$

At any putative finite maximal lifetime this inhomogeneous action stays finite; M3.1 native continuation excludes that lifetime. The same argument works on the torus (or simply use periodic norm equivalence). All compatible prefixes give a single global actual solution with finite total homogeneous action. M4.5 and R01/R02 turn the exact graph hits into the specified native representatives; no existence of an all-data representative is assumed.

This is an ordinary, unmodified-equation certificate. It differs from the older P03.2C/M10.6 closed modified-flow budget: no globally existing modified cutoff trajectory is required, and no equality-case admission is asserted for the present strict budget. The signed projected defect is formed before taking norms.

## 3. Exact-reference stability and larger small-data radius

For an exact global reference v=u_a the defect vanishes, and the same stopped energy proof leaves ν z instead of νz/2. Writing Z∞ for its finite homogeneous action, we obtain the stronger tube

$$
\boxed{\|b-a\|_{\dot H^s}<\frac{\nu}{4D}e^{-108Z_\infty}
\quad\Longrightarrow\quad
b\text{ is globally finite-action admitted}.}
$$

In fact sup_t||u_b−u_a||_(dot H^s)²≤e^(216Z∞)||b−a||² and ν∫||u_b−u_a||_(dot H^(s+1))²≤the same right side. This improves the periodic radius ν e^(−218Z∞)/(64D) from M4.4a by the factor 16 exp(110Z∞) for a matching D, and extends the finite-energy tube to R^d without an exp(νT) growth factor. This is relative openness in the homogeneous critical norm on the finite-energy data class, not an extension to arbitrary infinite-energy homogeneous distributions.

At zero reference, do not need to use the stopped mixed-term budget. The exact solution itself has

$$
\boxed{y'+2(\nu-D\sqrt y)z\le0,\quad
y=\|u\|_{\dot H^s}^2,\quad z=\|u\|_{\dot H^{s+1}}^2.}
$$

If D||a||_(dot H^s)<ν, continuity and a first-exit argument below ν/D give y(t)≤y(0); for example stop at any radius strictly between the initial norm and ν/D, where y is nonincreasing, so the stop is impossible. With η=ν−D||a||>0, integrate to obtain 2η∫z≤||a||², hence

$$
\boxed{\mathcal A_\infty(u)=\int_0^\infty\|u\|_{\dot H^\alpha}^4
\le\frac{\|a\|_{\dot H^s}^4}{2(\nu-D\|a\|_{\dot H^s})}.}
$$

As before use actual L² energy and finite-horizon inhomogeneous continuation to globalize. The strict radius ν/D is four times the earlier sufficient contraction radius ν/(4D) for the same homogeneous constant, not a comparison with the frozen CH01 C_NL or a claim of optimality. Equality at ν/D is not proved.

## 4. All-dimensional eventual smallness for finite-action solutions (M4.4g)

Suppose an actual global trajectory u has finite total homogeneous critical action. Its nonlinear forcing f=−B(u,u) has finite L² dot H^(s−1) norm. For each τ>0 and t≥τ compare u to the actual heat lift E_(t−τ)u(τ). Their difference has zero initial trace and forcing f, so Section 1 gives

$$
\|u(t)-e^{-\nu(t-\tau)A}u(\tau)\|_{\dot H^s}
\le\nu^{-1/2}\|f\|_{L^2(\tau,\infty;\dot H^{s-1})}.
$$

For fixed τ, the heat norm tends to zero as t→∞ by dominated convergence (λ>0 on the nonzero periodic modes and a.e. in Euclidean Fourier space). Taking limsup then τ→∞ gives

$$
\boxed{\lim_{t\to\infty}\|u(t)\|_{\dot H^s}=0.}
$$

Thus every finite-action solution enters the strict homogeneous energy small ball. Conversely, an actual finite native prefix ending at c with D||c||_(dot H^s)<ν glues to a global finite-action small solution, by native restriction uniqueness and strong-trace compatibility. Therefore the finite-action global domain equals the union over finite times τ of the finite-horizon admitted data whose solutions at some restart time ≤τ have norm strictly below ν/D. These sets are open in the inhomogeneous data topology: for any particular witness restart time use the open finite-horizon domain, continuous solution and trace maps and strict inequality. They increase with the allowed horizon bound **when defined by existence of a restart by that time**, not by demanding smallness only at the terminal time. Relative homogeneous openness of the union follows independently from Section 3.

No finite-action assumption on arbitrary global trajectories in d≥5 is inferred.

## 5. Euclidean polynomial survival tail (M4.4h)

For d=3,4, s∈{1/2,1}. On an existing R^d regular prefix, interpolate between L² and dot H¹:

$$
\|u(t)\|_{\dot H^s}^2\le
\|u(t)\|_2^{2(1-s)}\|\nabla u(t)\|_2^{2s}.
$$

Ordinary energy gives sup||u||₂≤M=||a||₂ and ∫₀^T||∇u||₂²≤M²/(2ν). Jensen/Hölder for 0<s≤1 yields

$$
\frac1T\int_0^T\|u(t)\|_{\dot H^s}^2dt
\le\frac{M^2}{(2\nu T)^s}.
$$

If

$$
\boxed{T>\frac1{2\nu}
\left(\frac{D^2\|a\|_2^2}{\nu^2}\right)^{1/s},}
$$

the average is strictly below (ν/D)², so an interior restart has a small critical trace. Apply Section 3 and glue. In d=3 this threshold is D⁴||a||₂⁴/(2ν⁵), in d=4 it is D²||a||₂²/(2ν³); the zero datum is separate. This does not claim optimal constants or identify the threshold with the registered QFB cutoff. It requires the actual regular prefix; no continuation across a possible earlier singularity.

A global trajectory supplies such a prefix, hence has finite homogeneous action. In d=2 the direct homogeneous energy bound already supplies finite action on R² as well as T². Combining with the previous periodic d≤4 argument gives, for both domains and d=2,3,4, equivalence of global native graph regularity and finite total homogeneous critical action. Section 3 makes these global domains relatively open in the homogeneous norm on finite-energy critical data. For the previous periodic logarithmic survival criterion one may replace the ratio 8D²λ₀^s||a||₂²/ν² inside log_+ by D²λ₀^s||a||₂²/(2ν²) using the enlarged small radius; the original sufficient threshold remains valid and is not overwritten.

## 6. Complete finite-prefix heat-defect certificate (M4.4i)

Choose a finite reference prefix v∈X_τ^s with c=v(τ) and extend it by the explicit heat flow after τ. The common strong trace at τ removes any jump in the distributional time derivative, so the concatenated reference belongs to the actual finite-horizon graph on each finite interval. It need not be smooth across the joining time. On the heat tail the defect is exactly B(heat,heat).

For free heat from c, the homogeneous energy equality gives sup||heat||_(dot H^s)²≤||c||² and 2ν∫||heat||_(dot H^(s+1))²≤||c||². Consequently its critical action is at most ||c||⁴/(2ν). Its squared defect integral is at most D²||c||⁴/(2ν). Define solely finite-prefix budgets

$$
\begin{aligned}
B_{\rm pre}
&=\int_0^\tau\|v\|_{\dot H^\alpha}^4dt+
\frac{\|c\|_{\dot H^s}^4}{2\nu},\\
E_{\rm pre}(b)
&=\|b-v(0)\|_{\dot H^s}^2+
\frac2\nu\int_0^\tau\|v_t+\nu Av+\mathcal B(v,v)\|_{\dot H^{s-1}}^2dt+
\frac{D^2}{\nu^2}\|c\|_{\dot H^s}^4.
\end{aligned}
$$

The global action and mismatch/defect of the concatenated reference are bounded by D⁴ν⁻³B_pre and E_pre. Thus

$$
\boxed{\frac{16D^2}{\nu^2} E_{\rm pre}(b)
\exp(216D^4\nu^{-3} B_{\rm pre})<1}
$$

suffices for actual global finite-action admission at b. No exact nonlinear prefix or pre-existing global reference is required for sufficiency; the supplied finite reference only needs actual trace, forcing and verified budget.

For necessity, if b has a known global finite-action solution u, choose τ large with ||u(τ)||_(dot H^s) small by Section 4. Its actual prefix has zero residual and exact trace. Then B_pre remains bounded as τ→∞ and E_pre→0, so the strict inequality holds at a finite τ. It also persists for sufficiently close **band-smooth finite-prefix approximants**, as follows.

On that fixed interval write a=b and f=u_t+νAu=−B(u,u). Both the inhomogeneous and homogeneous forcing L² norms of f are finite by the two calibrated product bounds. Approximate a by symmetric band cutoffs and f by simultaneous frequency cutoffs in the two weighted L² norms. Dominated convergence removes the high and low cuts. On each bounded annulus away from zero the homogeneous and inhomogeneous norms are equivalent, so finite sums of smooth scalar time functions times fixed band-supported constrained vectors approximate f in both norms (simple-function density and scalar smooth L² approximation on the finite interval). Reality, transverse constraint and periodic zero mode are preserved. Construct the actual native linear Stokes paths v_j from the approximated coordinate pairs. On the torus these have finite Fourier support; on R^d they have bounded frequency annuli and hence actual spatial smoothness by Fourier L¹ moment estimates, not finite spatial rank. The bounded-band evolution with smooth forcing is smooth in time on the prefix.

The inhomogeneous native Stokes estimate and the homogeneous linear difference estimate from Section 1 give convergence in the actual inhomogeneous graph and in C_t dot H^s∩L²_t dot H^(s+1), hence in L⁴_t dot H^α. In particular the initial and final homogeneous traces converge. The actual residual v_j,t+νAv_j+B(v_j,v_j) converges to zero in L² dot H^(s−1) by forcing convergence and the homogeneous bilinear bound. Therefore both finite-prefix budgets converge to those of the original exact prefix, preserving the strict inequality for a sufficiently close band-smooth reference. No arbitrary inhomogeneous forcing is assumed to belong to the homogeneous norm; the simultaneous approximation is applied to this actual nonlinear forcing.

This proves an exact existential characterization of the global finite-action domain by a finite reference prefix and explicit heat-tail bounds. It is not a decision algorithm, a verified numerical certificate for any specified arbitrary datum, or a proof that every datum has such a prefix. It supplies a concrete target for constructive reference generators such as AB18.

## Additive supporting endpoint register

| Proposed index | Name | Distinct contribution |
| --- | --- | --- |
| M4.2b | `GGH_HOMOGENEOUS_CRITICAL_PRODUCT_NATIVE` | Extends M4.2's inhomogeneous and periodic homogeneous estimates to finite-energy Euclidean trajectories, including the negative forcing order at d=2, without asserting an onto pure homogeneous Euclidean Stokes graph. |
| M4.3b | `GGH_HOMOGENEOUS_ENERGY_SMALL_BALL` | Strict energy radius ν/D versus ν/(4D) from the previous zero-reference contraction with the same D; not a comparison to the independently frozen CH01 C_NL. |
| M4.4e | `GGH_HOMOGENEOUS_ENERGY_GLOBAL_STABILITY` | Extends M4.4a to R^d with no horizon-expanding low-frequency factor; periodic sufficient radius larger by 16 exp(110Z∞) for matching D. Difference energy proof rather than inverse norm. |
| M4.4f | `GGH_GLOBAL_REFERENCE_DEFECT_ADMISSION` | Ordinary unmodified NSE stability about arbitrary approximate global reference with finite signed projected defect. Unlike P03.2C/M10.6, no modified cutoff evolution or closed-budget premise; unlike M5.2b, no response chart or inverse norm needed. |
| M4.4g | `GGH_FINITE_ACTION_IFF_SMALL_RESTART` | All-dimensional actual heat-tail decay and exact eventual-smallness characterization, not the previous d≤4 energy cutoff or only a sufficient restart implication. |
| M4.4h | `GGH_EUCLIDEAN_DLE4_POLYNOMIAL_SURVIVAL_TAIL` | Euclidean energy-based prefix-to-tail criterion without a spectral gap. Separate from QFB and previous periodic logarithmic threshold; constants use D, not a literature-optimal cutoff. |
| M4.4i | `GGH_FINITE_PREFIX_HEAT_DEFECT_CERTIFICATE_COMPLETE` | Exact certificate completeness for the finite-action domain using only finite-prefix quantities and explicit heat-tail bounds; stronger than a generic sufficient residual condition and no required exact nonlinear prefix for sufficiency. |

## Evidence boundary

These are mathematical derivations under the native graph/trace/physical calibration and homogeneous Fourier adapters, not new Lean-verified declarations or literature-novelty claims. The prior P03.2C and M10.6 closed modified-flow budget, original CH01 constant, safe-Sobolev frozen metric, AB01–AB64 and 48 canonical construction targets are preserved. AB63 in d≥3, universal coverage and actual obstruction existence remain open. No new Lean/Lake/kernel execution, provider adoption, hashing, final certification or proof promotion took place.

Pinned source anchors previously inspected (no newly elaborated types):

| Source | Names | Scope |
| --- | --- | --- |
| LpSpace.lean | [`fourierTransformₗᵢ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L50), [`norm_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89), [`fourier_toTemperedDistribution_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L120) | Euclidean Plancherel and distribution identification; homogeneous weighted estimates are new derivations. |
| Convolution.lean | [`fourier_bilin_convolution_eq_integral`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/Convolution.lean#L55), [`fourier_bilin_convolution_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/Convolution.lean#L87), [`fourier_convolution`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/Convolution.lean#L160) | Fourier product/convolution calibration with actual source hypotheses; two-sided homogeneous dyadic estimates remain to formalize. |
| AddCircleMulti.lean | [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226), [`UnitAddTorus.hasSum_sq_mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L301) | Periodic Parseval and nonzero-frequency weighted estimates. |
| DominatedConvergence.lean | [`tendsto_integral_of_dominated_convergence`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L57), [`tendsto_integral_filter_of_dominated_convergence`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L67) | Homogeneous band convergence, heat strong stability and mixed weighted approximation. |
| AbsolutelyContinuousFun.lean | [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225), [`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L245) | Scalar AC pivot budget and integrating factor after native energy identity. |
| SimpleFuncDenseLp.lean | [`MeasureTheory.Lp.simpleFunc.denseRange`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L671) | Finite-time smooth forcing approximation from simple functions; prove simultaneous mixed-norm convergence on bounded annuli. |
| SmoothApprox.lean | [`UniformContinuous.exists_contDiff_dist_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean#L48), [`ContinuousMap.dense_setOfPred_contDiff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean#L55) | Temporal smoothing support; not alone an L² density theorem. |
| CriticalFourierInterpolation.lean | [`SingularClosure.finite_weighted_fourier_interpolation`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L33), [`SingularClosure.criticalEnergy_interpolation`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L87) | Finite Fourier interpolation pattern in periodic dimension three; not generic homogeneous norm theorem. |
| CriticalSmoothEnergy.lean | [`SingularClosure.CRITICAL_SMOOTH_NSE_ENERGY_IDENTITY`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothEnergy.lean#L216) | Periodic physical energy model; arbitrary-dimensional integration-by-parts adapter remains. |
| HeatSemigroup.lean | [`heatValue`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatSemigroup.lean#L39), [`heatL2_fourier_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatSemigroup.lean#L100), [`heatL2_continuous`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatSemigroup.lean#L221) | Concrete Euclidean R3 heat support, generic dimension and homogeneous action estimate separate. |

[Previous scoped coverage](SCOPED_GLOBAL_COVERAGE_B_TIER.md) · [Native response](M4_2_NATIVE_RESPONSE_B_TIER.md) · [Native regularity](M3_1_EXACT_GRAPH_REGULARITY_B_TIER.md) · [Machine-readable register](GLOBAL_DEFECT_ADMISSION_B_TIER.json)
