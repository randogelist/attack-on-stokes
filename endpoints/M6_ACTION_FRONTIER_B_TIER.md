# M6 — Critical action, quantitative frontier and flat admission gauge

**B-Tier mathematical derivation, native formalization open.** Builds on the existing M4.1–4.3, M3.1 and M5 response/atlas derivations. Base `cff9160e6b23cde16b9efb1520a7585aa0334448`; provider observed `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted). Five additive support indices; 48 canonical construction targets unchanged.

## 1. Sharpen M4.2: exponential action response

Fix d≥2, Ω=T^d or R^d, ν,T>0, s=d/2−1 and α=s+1/2. Work in the calibrated inhomogeneous critical graph norm ||x||_X²=||tr x||_Hs²+ν⁻¹||x_t+νAx||²_L²H^(s−1). On solenoidal fields A=−Δ, W=I+A. Let D>0 bound the symmetric projected convection as in M4.2, c_T=e^(νT)ν^(−1/4), κ_T=D e^(2νT)/ν. Define

$$
\mathcal A_T(u)=\int_0^T\|u(t)\|_{H^\alpha}^4dt,\qquad
Z_T(u)=D^4\nu^{-3}\mathcal A_T(u).
$$

For any u∈X, use the existing two-sided L_u inverse and set h=R_u e for arbitrary e∈X. If S_T e=(b,g), then

$$
h_t+\nu Ah+2B_{\mathrm{sym}}(u,h)=g,\qquad h(0)=b.
$$

Put y(t)=||h(t)||_Hs², z(t)=||h(t)||_H^(s+1)², U(t)=||u(t)||_Hα and G(t)=||g(t)||_H^(s−1). The actual weak-derivative pivot energy identity is y′=2 Re⟨h_t,Wh⟩_(s−1) a.e. To justify it on X, use bounded Fourier cutoffs, the AC Hilbert primitive on each band, and pass in the integrated identity by L² convergence of h_t and Wh, plus continuous H^s trace convergence from M4.1. Thus y is AC and the formula holds. No classical initial differentiability premise.

Since ⟨Ah,Wh⟩_(s−1)=z−y and ||h||_Hα≤y^(1/4)z^(1/4), the product estimate gives

$$
y'+2\nu z\le 2\nu y+2Gz^{1/2}+4DUy^{1/4}z^{3/4}.
$$

Apply 2G√z≤(ν/2)z+2G²/ν. Maximizing C z^(3/4)−(ν/2)z over z≥0 gives 27 C⁴/(32ν³). With C=4DU y^(1/4), this yields the second Young bound (ν/2)z+216D⁴ν⁻³U⁴ y. Hence

$$
\boxed{y'+\nu z\le(2\nu+216D^4\nu^{-3}U^4)y+2\nu^{-1}G^2.}
$$

The nonnegative coefficient is integrable. Multiply by exp(−∫(2ν+216D⁴ν⁻³U⁴)); use the scalar AC product rule and fundamental theorem of calculus. With K=2νT+216 Z_T(u) this gives sup y≤M and ν∫z≤M, where M=2e^K||e||_X². The same primitive argument gives both bounds simultaneously (the factor converting weighted dissipation to unweighted is at most e^K). Thus

$$
\|h\|_{L^4H^\alpha}\le \sqrt{M}\nu^{-1/4}.
$$

By the exact graph-coordinate triangle inequality, h has trace b and forcing g−2B_sym(u,h), so

$$
\begin{aligned}
\|h\|_X
&\le\|e\|_X+2D\nu^{-1/2}\|u\|_{L^4H^\alpha}\|h\|_{L^4H^\alpha}\\
&\le [1+2\sqrt2\,Z_T(u)^{1/4}e^{\nu T+108Z_T(u)}]\|e\|_X.
\end{aligned}
$$

Using Z^(1/4)≤e^Z and 1+2√2≤4 proves

$$
\boxed{\|R_u\|\le4e^{\nu T+109Z_T(u)}}.
$$

The inverse already exists by the finite-cell argument; this is a new a priori estimate on it, not an independent assumed solvability. The single exponential improves asymptotic dependence relative to the old finite-cell majorant when expressed on large graph balls (use Z≤D⁴ν⁻⁴e^(4νT)||u||_X⁴); not a pointwise comparison of the two numerical bounds. Constants are sufficient and not optimal. The earlier finite-cell route is retained.

## 2. Quantitative boundary action (M6.7a)

Let a∈D_T^c, u=U_T(a), and a_*∉D_T^c. δ=||a−a_*||>0. M5.2b gives 1/(2√(κ_Tδ))≤||R_u||. Section 1 implies

$$
\boxed{Z_T(u)\ge\frac1{109}
\left[\log\frac{1}{8\sqrt{\kappa_T\delta}}-\nu T\right]_+.}
$$

Equivalently δ≥(64κ_T)⁻¹ exp(−2νT−218Z_T(u)). Taking infimum over missing points is legitimate since the bound is independent of the chosen point; a nonempty complement is required to use finite distance. This is a lower bound for action on approaching any actual missing datum, not a constructed missing datum or an upper bound controlling action.

## 3. Action compactification (M6.7b)

At an exact hit the Stokes forcing is −B(u,u), so

$$
\|u\|_X^2=\|a\|_{H^s}^2+\nu^{-1}\|B(u,u)\|_{L^2H^{s-1}}^2
\le\|a\|_{H^s}^2+D^2\nu^{-1}\mathcal A_T(u).
$$

Conversely \(\mathcal A_T(u)\le c_T^4\|u\|_X^4\). Along bounded data, action divergence and graph-norm divergence are equivalent. If a sequence of admitted data converges with bounded action, the first inequality gives a bounded graph layer, and the M4.2 midpoint inverse bound makes witnesses Cauchy. The exact limiting graph hit is admitted by native calibration; L⁴H^α convergence via c_T gives convergence of action and preserves its upper bound. Thus finite action sublevels are ambient closed (use subsequences if a general sequence includes off-domain points). On the admitted open domain action is continuous by the same L⁴ embedding and chart continuity.

Define Zbar_T(a)=Z_T(U_T(a)) on D and +∞ off D, with the usual compactified order topology on [0,+∞]. At any nonadmitted point every finite sublevel is closed and avoids that point; consequently every neighborhood of +∞ has a neighborhood preimage there. This is continuity of the extended action and D={Zbar_T<∞}. On any compact data set K, finite action sublevels intersect K in compact subsets of D, and their witness sets are compact by continuous U_T. No compactness claim for infinite-dimensional action balls or global admission density.

## 4. A flat global admission gauge (M6.7c)

The coordinate \(Z(a)=D^4\nu^{-3}\|U_T(a)\|_{L^4H^\alpha}^4\) on D is analytic as a continuous quartic polynomial on the real L⁴ Hilbert-valued trajectory space composed with the analytic solution chart. Its first derivative obeys

$$
|DZ(a)[h]|\le4D^4\nu^{-3}\|u\|_{L^4H^\alpha}^3\,c_T\|R_u\|\,\|h\|
\le16\kappa_T Z^{3/4}e^{109 Z}\|h\|.
$$

Here κ_T includes both e^(νT) factors. Therefore the function exp(−110 Zbar_T), with value 0 at infinity, is globally 1760κ_T-Lipschitz: the derivative inside D is bounded by 1760κ_T since Z^(3/4)e^(−Z)≤1. Continuity at the complement follows from Section 3. On a segment wholly in D use the derivative bound; otherwise integrate from the endpoints along their own admitted components to their respective boundary points, at which the function is zero. The relevant component lengths sum to at most the segment length. Endpoints outside D give zero directly. This proves the claimed ambient Lipschitz bound without assuming convexity of D.

A stronger smooth gauge is

$$
\boxed{\chi_T(a)=
\begin{cases}
e^{-Z(a)^2},&a\in D,\\
0,&a\notin D.
\end{cases}}
$$

To prove flat extension, use the existing Catalan response expansion at each admitted center. The continuous symmetric n-linear coefficient bound yields

$$
\|D^n U_T(a)\|\le n!\,4^{n-1}\kappa_T^{n-1}\|R_u\|^{2n-1},\quad n\ge1,
$$

because ||J_a||≤||R_u||. After composing with the L⁴ embedding, each derivative of U has the same exponential type with level-dependent constant. The quartic action is represented by the integral of a continuous four-linear Hilbert pairing product, with operator bound by Hölder. For its k-th derivative, terms consist of at most four factors of u or derivatives of u, and the sum of positive derivative orders is k. Each undifferentiated factor has L⁴ norm proportional to Z^(1/4), while the exponent of the R bounds in differentiated factors is Σ(2j−1)≤2k. Hence for k≥1 there is a finite context/order constant C_k such that

$$
\|D^k Z(a)\|\le C_k(1+Z)e^{218 k Z}.
$$

The kth derivative of exp(−Z²) is a finite sum of chain-rule products; scalar derivatives of exp(−z²) are polynomials of degree at most k times exp(−z²). Bounding all products gives

$$
\boxed{\|D^k\chi_T(a)\|\le C'_k(1+Z)^{2k}e^{-Z^2+218 k Z}}
$$

on D for k≥1 (and the zeroth order is bounded by 1). The right side is bounded for Z≥0 and tends to zero as Z→∞. Thus every derivative on D has a continuous zero extension to the complement, by Section 3.

For rigor, prove by induction these extended multilinear-map-valued derivatives are the actual Fréchet derivatives of the extension. At a point x outside D, the extension of D^kχ is zero. If x+h∈D, on the line segment x+th choose the last point outside D before x+h (the complement is closed). The final segment lies in D and starts at a point where the extended D^kχ is zero. Integrate the derivative on closed interior subsegments and pass to the endpoint by continuity. The norm of the difference is at most ||h|| times the supremum of the extended D^(k+1)χ on that segment. This supremum tends to zero as h→0, since the extension of D^(k+1)χ is continuous and zero at x. This proves derivative zero at x, including boundary; if x+h is outside D the difference is zero directly. On D, differentiability already holds. Thus χ is globally C∞ with every derivative globally bounded and flat on the complement, and {χ>0}=D exactly.

This does not make χ analytic across a frontier, prove it positive at all data, or provide an algorithm for evaluating it at an unknown datum. In particular a bounded derivative of a flat gauge does not give the singularly normalized derivative estimate in AB63. AB60 is a distinct weighted prime-mass coordinate.

## 5. Retain the M6 density theorem and derive frontier measure

M6.1: actual Stokes-coordinate isometry sends the dense smooth datum/forcing pairs from M4.5 to a dense smooth reference-path core. The heat image is separately closed and its smooth heat core dense in it. M6.2: J_a is continuous bounded below (tr J_a=I), so the Hilbert tangent fibre is closed; smooth tangent density is transported from H_c. M6.3: D is open and smooth data dense in H_c, so smooth admitted data are relatively dense in D; continuity of U_T transports this to relative solution-manifold density. These do not establish ambient density of admission.

For M6.4–6.6 fix a finite-dimensional real linear V of dimension m>0 and let U be its open admitted part. For every unit direction θ, the preimage A_θ={τ:e^τθ∈U} is open in R. Its interval components are countable by assigning distinct rational anchors. The finite endpoint set is countable. For each fixed rational r, the direction domain where r∈A_θ is open. On it let α_r(θ),β_r(θ) be extended-real endpoints of the component containing r. The condition β_r>t for t≥r is equivalent to [r,t]⊂A_θ, an open condition in θ by compactness of [r,t] and joint openness; for t<r it holds automatically. Thus β_r is lower semicontinuous, and analogously α_r is upper semicontinuous. Their finite graphs are Borel on the anchor domains (extended-real measurable functions, restrict to finite values), and the accessible relation is their countable union. The polar map is a homeomorphism onto V minus zero, so the corresponding set is Borel.

One may avoid polar integral formalization by an orthonormal coordinate chart on the sectors x_i≠0 with fixed sign σ. Write x=t σ(e_i+Σ_{j≠i}p_j e_j), t>0, p∈R^(m−1). This parametrizes the sector bijectively and continuously with continuous inverse. For each p, the t-section of the accessible radial relation is countable (normalizing the direction only rescales t). Thus it is product-null by Borel Fubini. On a countable exhaustion by bounded closed p,t boxes (t bounded away from 0) the map is Lipschitz, so each null set has null image under the calibrated m-dimensional volume/Hausdorff interface. Their countable union over boxes and finitely many i,σ gives nullity in V. For m=1, use the two half-lines directly. This establishes the existing M6.6 statement. It does not imply the whole boundary is null.

## 6. New affine directional nullity (M6.6a)

For any finite-dimensional affine section V and fixed nonzero parallel direction v, choose a unit vector in its direction and an affine orthogonal transversal Y, so x=y+t v_unit. In this coordinate decomposition the admitted preimage is open. For each y its open t-section has countably many interval components. The same rational-anchor endpoint functions on Y are upper/lower semicontinuous on their open anchor domains, hence finite endpoint graphs Borel. Their countable union has null t-fibres, so by Fubini and the isometric affine coordinate identification the directional accessible set is null in V. In dimension one the countability argument alone suffices. A countable union over directions is again Borel and null. No assertion about uncountably many directions, arbitrary affine sections of the original radial set, or nullity of the entire nonadmitted remainder.

## Proposed supporting endpoint register

| Index | Name | Distinct contribution |
| --- | --- | --- |
| M4.2a | `GGH_CRITICAL_ACTION_RESPONSE_EXPONENTIAL` | Refines M4.2 finite-cell majorant by an action-dependent single exponential; not AB63 domination. |
| M6.7a | `GGH_LOGARITHMIC_BOUNDARY_ACTION` | Quantitative necessary lower bound for critical action near a missing datum, beyond AB23 and M5.2b. |
| M6.7b | `GGH_ACTION_COMPACTIFIED_ADMISSION` | Exact extended action topology and closed action exhaustion; distinct from AB60 weighted prime-coordinate ratio. |
| M6.7c | `GGH_GLOBAL_FLAT_ADMISSION_GAUGE` | A concrete flat smooth ambient defining function of the admitted domain, obtained from critical action and all-orders response. Not the AB60 prime escape coordinate or a proof of coverage. |
| M6.6a | `GGH_AFFINE_DIRECTIONAL_FRONTIER_NULL` | Extends existing centered radial accessibility result to arbitrary affine sections and fixed line directions; no nullity of whole ambient boundary. |

## Evidence and scope

The results are B-Tier mathematical derivations conditional on actual native graph/response realization. The frozen safe-order intersection metric is not replaced; the current constants are for the inhomogeneous critical Stokes pullback metric. The homogeneous periodic adapter needs its own calibrated constants. No evidence of actual frontier existence or global coverage is supplied. Canonical 48 targets, AB01–AB64 and historical receipts remain unchanged; ten cumulative supporting indices since M5. No Lean/Lake/kernel execution, provider adoption, hashing, final certification or proof promotion took place.

Previously indexed exact Mathlib source anchors (not newly elaborated types):

| File | Located source names | Scope |
| --- | --- | --- |
| AbsolutelyContinuousFun.lean | [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225), [`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L245) | Scalar AC integrating factor; native pivot energy identity requires separate completion. |
| Gronwall.lean | [`le_gronwallBound_of_liminf_deriv_right_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/Gronwall.lean#L112), [`norm_le_gronwallBound_of_norm_deriv_right_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/Gronwall.lean#L134) | Supporting comparison source; these signatures are not the claimed variable-coefficient AC energy theorem. |
| Basic.lean | [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631) | Countable interval components via rational anchors. |
| NullSingletonClass.lean | [`Set.Countable.measure_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean#L58) | Countable fibres have Lebesgue measure zero. |
| Order.lean | [`UpperSemicontinuous.measurable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L648), [`LowerSemicontinuous.measurable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L685) | Extended endpoint functions on open anchor domains. |
| Prod.lean | [`MeasureTheory.Measure.measure_prod_null_of_ae_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L384), [`MeasureTheory.Measure.measure_prod_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L399) | Product Fubini nullity of Borel endpoint relation. |
| Hausdorff.lean | [`LipschitzOnWith.hausdorffMeasure_image_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L724), [`LipschitzWith.hausdorffMeasure_image_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L736), [`MeasureTheory.hausdorffMeasure_pi_real`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L879) | Bounded chart Lipschitz null transport and volume calibration. |
| InnerProductSpace.lean | [`OrthonormalBasis.measurePreserving_repr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L111), [`OrthonormalBasis.measurePreserving_repr_symm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L114) | Finite-dimensional inner product coordinates. |

[M4.2 native response](M4_2_NATIVE_RESPONSE_B_TIER.md) · [M5 analytic atlas](M5_NATIVE_ATLAS_B_TIER.md) · [Machine-readable M6 register](M6_ACTION_FRONTIER_B_TIER.json)
