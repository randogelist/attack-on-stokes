# M5 — Native atlas, analytic response and tangent Lie structure

**B-Tier mathematical derivation on top of M4.1, M4.2, M3.1.** Base `d85a8c37dcca0b3d55f185959455d39939817d4b`. Provider observed `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted). Native formal instantiation remains pending. Five supporting index-worthy endpoints are proposed additively; canonical M1–M11, AB01–AB64 and 48 construction targets remain unchanged.

## 1. Analytic local response (M5.2a)

Let H=H_c, X=X_T^s be the actual calibrated real Hilbert graph, E:H→X the heat isometry, F=I−Q(·,·) on the diagonal, L_u=DF(u), R_u=L_u⁻¹, and κ>0 a bound for the symmetric bilinear Q. Suppose F(u)=Ea. For a datum increment h set b=R_u E h and P=R_u Q, β=κ||R_u||. The exact quadratic remainder yields

$$
F(u+w)=E(a+h)\quad\Longleftrightarrow\quad w=b+P(w,w).
$$

Define homogeneous polynomials w₁=b, wₙ=Σ_{j=1}^{n−1}P(wⱼ,wₙ₋ⱼ). By induction using the Catalan recursion,

$$
\boxed{\|w_n\|\le \operatorname{Cat}_{n-1}\beta^{n-1}\|b\|^n.}
$$

To realize an analytic series, construct continuous n-linear coefficients recursively by inserting the first j arguments and last n−j arguments into the previously constructed coefficient maps and applying P; sum over j, optionally symmetrize. Their operator norms are at most Cat_(n−1) β^(n−1)||J_a||^n with J_a=R_u E. The diagonal is w_n(h). Since Cat_n≤4^n, the series converges absolutely and locally uniformly on 4β||J_a||||h||<1. The absolutely convergent double sum of P(w_j,w_k) is regrouped by total degree, yielding w=b+P(w,w). The exact quadratic identity and M4.2 injectivity identify it with the unique actual solution chart. The same proof with b=R_u e for arbitrary target increment e proves analytic inverse of F on its open image. Each admitted center has its own radius; no uniform global radius claimed.

In particular AB38's known formulas follow as the first two coefficients:

$$
DU_T(a)h=J_a h,\qquad D^2U_T(a)[h,k]=2R_uQ(J_a h,J_a k).
$$

They are not registered again as new endpoints. A multilinear coefficient bound additionally supplies the usual n! bound on derivatives at the center after symmetrization.

## 2. Response radius and boundary divergence (M5.2b)

$$
\boxed{B_H(a,(4\kappa\|R_u\|\|J_a\|)^{-1})\subset D_T^c.}
$$

Here κ>0 can always be chosen positive, and for nontrivial H, ||J_a||≥1 since tr J_a=I (trace norm 1); ||J_a||≤||R_u||. For any nonadmitted a_*∈H,

$$
4\kappa\|R_u\|\|J_a\|\|a-a_*\|_H\ge1,\qquad
\boxed{\|R_u\|\ge\frac{1}{2\sqrt{\kappa\|a-a_*\|_H}}.}
$$

Equivalently the full linearization lower bound satisfies

$$
\inf_{\|z\|=1}\|L_u z\|^2=\|R_u\|^{-2}\le4\kappa\|a-a_*\|_H.
$$

The equality follows from bounded invertibility: lower bound ≥||R||⁻² and choose unit targets approximating the inverse operator norm to get the opposite inequality. With the fixed Hilbert metric this is the bottom Rayleigh quotient of L_u*L_u. It does not show decay of any particular residual-direction packet score or prove existence of a nonadmitted point. For a convergent admitted sequence approaching a nonadmitted point, the inverse norms diverge and the full lower bound vanishes; compare AB23's distinct graph-norm escape.

## 3. Split Hilbert solution manifold (M5.2c)

The heat range E(H) is closed and complemented since E is an isometry and tr E=I; in scaled Stokes coordinates it is H×{0}. F maps X bijectively and analytically onto an open subset O=F(X) with analytic inverse, by M4.2 and the local expansion above. The exact unforced solution set M=F⁻¹(E(H)) is closed in X by continuity and closed heat range. In the F chart it is O∩E(H), a relatively open subset of a complemented subspace. Thus M is a split real-analytic embedded Hilbert submanifold, with chart U:D_T^c→M and inverse trace; D_T^c=E⁻¹(O) is open. M need not be a linear subspace or complete with a manifold metric.

At u=U(a), its Hilbert tangent is

$$
T_u M=R_u E(H)=J_a(H).
$$

Since tr Q=0, tr L_u=tr, hence tr R_u=tr and tr J_a=I. Every x∈X has the unique decomposition x=J_a tr x+(x−J_a tr x), giving X=J_a(H)⊕ker tr. The operator J_a tr is bounded idempotent, identity on the tangent and zero on ker tr. This is generally an oblique, not an orthogonal, split. No identification of raw representative topology without explicitly choosing its atlas/quotient topology.

## 4. Compatible Frechet atlas (M5.1–M5.2)

Take r_k=s+k, k≥0, with a cofinal subsequence of safe levels r_k>d/2+1. For Euclidean space use H∞=⋂H^r, not arbitrary smooth L². The same compatible scale on the torus gives C∞_sigma,0. Each inclusion H^(r+1)→H^r is continuous and injective; identify common distributions. Equip S=⋂H^r with the metric Σ_k 2^(-k-1) min(1,||a−b||_(H^r_k)). A Cauchy sequence converges separately in each Hilbert level; the limits agree under inclusions, and the limit belongs to S and converges in this metric. The same proof works for X∞=⋂X_T^r using the native weak equation/derivative identification. Their seminorm topologies are locally convex and metrizable, and the spaces complete. Trace, heat, and Q at all required safe levels are compatible continuous maps. No assertion that the full nonlinear solution manifold is a vector space.

Define D^r={a∈H^r : an exact graph hit exists in X^r}. For each integer offset r≥s, M3.1 persistence and the reverse continuous inclusion give D^r=D^s∩H^r (for the required safe and critical levels). The actual solution U^r is the same witness as U^s by native uniqueness. For each safe level, the safe-order M4.2 product/causal inverse argument gives the local inverse theorem in that level. In particular D^r is open and U^r smooth (analytic at each Banach level).

On D∞=D^s∩S (open in S), U∞ takes values in X∞. Its derivative in a smooth direction h is the compatible family of DU^r(a)h, by differentiating the equality of the level maps under continuous linear inclusions. The derivative difference quotient converges in every level, hence in the projective limit. At each level the map (a,h)↦DU^r(a)h is continuous; initial topology of the projective limit implies joint continuity of the derivative in X∞. Repeat for all iterated directional derivatives (higher multilinear derivatives evaluated on directions). This proves Bastiani C∞, without claiming one common analytic radius at all levels. Trace is continuous linear and inverse on the exact solution set. The transported solution atlas is thus a Frechet chart; AB21 needs this topology, not a set bijection. On the smooth tangent fibre J_a:S→X∞ is continuous with inverse trace onto its image. The critical extension J_a:H→X is bounded below by the trace identity, giving closed Hilbert tangent range and M6.2 density from density of S. Smooth reference/heat density (M6.1) comes from M4.5; D∞ is relatively dense in D^s by openness and smooth-core density, with convergence of solution witnesses by critical chart continuity (M6.3). No full ambient admission density is asserted.

## 5. Smooth Lie fibre and tangent Gram (M5.3, M5.3a)

The vector-field bracket [h,k]=(h·∇)k−(k·∇)h preserves the solenoidal condition by divergence differentiation and cancellation of the two trace-of-product terms. On the torus its mean vanishes by periodic integration by parts with divergence-free inputs. On Euclidean H∞, safe Sobolev multiplication gives for each high r>d/2 the estimate ||[h,k]||_Hr≤C_r||h||_(H^(r+1))||k||_(H^(r+1)); it gives membership at every order and joint continuity in the Frechet topology, with the same argument on the torus. Identify h with derivation h·∇ on smooth scalar functions; its commutator is [h,k]·∇. Antisymmetry and Jacobi follow from the operator commutator and injectivity of this representation (test coordinate functions locally). Thus S is a real Frechet Lie algebra.

Transport by J_a:

$$
[J_a h,J_a k]_a=J_a[h,k],\qquad \mathfrak g_a=J_a(S).
$$

The transported bracket, Jacobi, and adjoint representation ad are continuous in the smooth fibre topology, and tr is the inverse. This is fibrewise, not an assertion that the admitted data domain itself is a Lie algebra or that the symmetric Duhamel product is a bracket.

For the scaled Stokes isometry \(\widetilde S:X\to H\oplus_2 L^2H^{s-1}\), \(\widetilde S x=(\operatorname{tr}x,\nu^{-1/2}(x_t+\nu Ax))\). Because L_u J_a h=E h, the second coordinate of J_a h is C_a h=−2ν^(-1/2) B_sym(u,J_a h). Thus

$$
\widetilde S J_a h=(h,C_a h),\qquad
\boxed{G_a=J_a^*J_a=I+C_a^*C_a.}
$$

In the calibrated real inner product,
$$
\|h\|_H^2\le\langle h,G_a h\rangle=\|J_a h\|_X^2\le\|R_u\|^2\|h\|_H^2.
$$
The positive self-adjoint G_a is bounded below by one in norm by Cauchy–Schwarz. Its range is closed by completeness, dense since its orthogonal complement is ker G_a=0, hence onto. Its inverse has norm≤1. Then
$$
\boxed{\Pi_{T_uM}=J_aG_a^{-1}J_a^*.}
$$
This is self-adjoint idempotent with range equal to J_a(H), hence the orthogonal projection. It is generally distinct from J_a tr. The pullback metric g_a(h,k)=<J_a h,J_a k>_X is positive, continuous and equivalent to the critical Hilbert metric; on smooth Frechet fibres it is a weak Hilbert metric (it does not define the stronger Frechet topology). These Gram formulas concern the data tangent, not the original residual response Gram or the frozen safe-order intersection metric. No coercivity floor of the latter follows.

## 6. Explicit critical Hilbert Lie-bracket obstruction (M5.3b)

On the unit T^d, d≥2, s=d/2−1, use h=e₁ sin(2πx₂), k_N=N^(−s)e₂ sin(2πN x₁), independent of other coordinates. Both real smooth mean-zero vector fields are solenoidal. Their H^s norms are uniformly bounded for N≥1 (h fixed; k_N has two frequencies of length N, so weighted norm comparable to N^s N^(−s)). Direct calculation gives

$$
[h,k_N]=2\pi N^{1-s}e_2\sin(2\pi x_2)\cos(2\pi N x_1)
-2\pi N^{-s}e_1\sin(2\pi N x_1)\cos(2\pi x_2).
$$

The e₂ component alone has four frequencies (±N,±1,0,…) with coefficient magnitude proportional to N^(1−s). Its H^s norm is at least c_d N, including s=0 in d=2. The e₁ term cannot cancel the orthogonal e₂ component. A bounded bilinear extension to H^s×H^s→H^s would bound these outputs uniformly, a contradiction. Equivalently k_N scaled by N^(-1/2) tends to zero while the bracket norm diverges. Since J_a gives equivalent Hilbert tangent norm, any continuous extension of the transported bracket would conjugate by trace and J_a to the impossible data bracket extension. This proves an obstruction on the periodic completion, not a Euclidean example or a failure of smooth Frechet Lie structure.

## Additive supporting endpoint register

| Proposed index | Name | Distinct contribution |
| --- | --- | --- |
| M5.2a | `GGH_CATALAN_ANALYTIC_RESPONSE` | Extends AB38 first/Hessian identities to a convergent all-order series, not a renaming of AB38. |
| M5.2b | `GGH_RESPONSE_RADIUS_BOUNDARY_ESCAPE` | Quantifies response-inverse divergence and full graph linearization lower-bound collapse, beyond AB23 witness norm escape. No claim that an actual nonadmitted boundary exists. |
| M5.2c | `GGH_SPLIT_ANALYTIC_SOLUTION_MANIFOLD` | Strengthens AB21 smooth atlas and M6.2 closed tangent to a split analytic ambient submanifold and explicit complement. Does not imply the solution manifold is a linear Hilbert space. |
| M5.3a | `GGH_TANGENT_GRAM_FACTORISATION` | Exact data-tangent Gram operator, not the full graph residual response Gram from E04/GP; connects tangent metric to a concrete forcing coordinate. |
| M5.3b | `GGH_CRITICAL_HILBERT_LIE_BRACKET_OBSTRUCTION` | Makes the previously cautious nonextension boundary of M5/M6 into a concrete periodic counterexample theorem. |

## Evidence boundary and pinned sources

All results are mathematical derivations conditional on the actual native graph and response realization, not newly verified Lean statements. Existing AB20–23 and AB38–39 are retained. The five subindices are supporting endpoints; the canonical 48 construction targets remain unchanged. Production registration is not armed, provider pin absent, and no Lean/Lake/kernel execution, hashing, or proof promotion took place. Universal coverage (AB63/M7) and actual obstruction existence (M8) remain open.

| Pinned source | Located headers | Use |
| --- | --- | --- |
| Basic.lean | [`catalan_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean#L59), [`catalan_succ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean#L61), [`catalan_eq_centralBinom_div`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean#L102) | Catalan recursion and bound via central binomial coefficient; construct continuous multilinear tree coefficients and analytic radius. |
| Basic.lean | [`HasFPowerSeriesOnBall`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Basic.lean#L73), [`HasFPowerSeriesAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Basic.lean#L94), [`AnalyticAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Basic.lean#L109), [`HasFPowerSeriesOnBall.hasFPowerSeriesAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Basic.lean#L132), [`HasFPowerSeriesOnBall.analyticAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Basic.lean#L139) | Banach power-series interface; actual coefficient series and norm/radius bound are new proof work. |
| ContDiff.lean | [`ContDiffAt.toOpenPartialHomeomorph`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L31), [`ContDiffAt.localInverse`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L55), [`ContDiffAt.to_localInverse`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L66) | Compatible local smooth inverses at each Sobolev level; projective-limit Bastiani proof separate. |
| WithSeminorms.lean | [`WithSeminorms`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/LocallyConvex/WithSeminorms.lean#L284), [`WithSeminorms.hasBasis`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/LocallyConvex/WithSeminorms.lean#L316), [`WithSeminorms.tendsto_nhds`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/LocallyConvex/WithSeminorms.lean#L399) | Seminorm topology and convergence; prove compatible countable completion and directional derivative continuity. |
| VectorField.lean | [`VectorField.lieBracket`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L59), [`VectorField.lieBracket_swap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L91), [`VectorField.lieBracket_add_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L175), [`ContDiff.lieBracket_vectorField`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L290), [`VectorField.leibniz_identity_lieBracket`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L460) | Ambient smooth vector-field bracket; restriction to solenoidal real mean-zero core and Jacobi need explicit argument. |
| Basic.lean | [`HasOrthogonalProjection.ofCompleteSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L54), [`starProjection`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L124), [`starProjection_inner_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L157), [`eq_starProjection_of_mem_of_inner_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L173) | Actual closed-range Hilbert orthogonal projection. |
| Adjoint.lean | [`ContinuousLinearMap.adjoint_inner_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L123), [`ContinuousLinearMap.adjoint_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L138), [`ContinuousLinearMap.ker_adjoint_comp_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L231), [`ContinuousLinearMap.norm_adjoint_comp_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L283) | Tangent Gram factorization and projector verification; no residual GP identity inferred. |

Historical local endpoint references and exact work-test classifications are in the JSON record. No new elaborated types are claimed.

[M4.2 response](M4_2_NATIVE_RESPONSE_B_TIER.md) · [M3.1 regularity](M3_1_EXACT_GRAPH_REGULARITY_B_TIER.md) · [Machine-readable M5 record](M5_NATIVE_ATLAS_B_TIER.json)
