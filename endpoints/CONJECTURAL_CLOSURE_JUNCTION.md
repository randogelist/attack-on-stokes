# Common conjectural junction — constructive and obstructive closure edges

**B-Tier:** common bridge derivation and two open conjectural closure hypotheses. Preserve the existing M7 GGH_C and M8 GGH_O, the macro goal GGH_REGULAR_REPRESENTATION and common M1–M6 tree. Base `0be2439fae9a81f2df7cebae333ca1604d4a9414`; provider observed `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted).

The objective is a common quantitative interface for the two complementary terminal outcomes, not a third independent coverage conjecture or a purported proof of either.

## 1. CJ01 — exact finite-horizon canonical admission junction on T³

Fix ν,T>0 and smooth real solenoidal mean-zero a on the unit T³. Use the original EP01 canonical family u_n at physical cutoff N=n+1. Its nonzero spherical Fourier projection is P_n. Use the actual homogeneous critical graph s=1/2, and the calibrated homogeneous product constant D=D_3 from M4.2b.

Define the two cutoff observables

$$
\mathcal A_n(a,T)=\int_0^T\|u_n(t)\|_{\dot H^1}^4dt,\qquad
\mathcal M_n(a,T)=\max_{0\le t\le T}\frac12\|\nabla u_n(t)\|_2^2.
$$

Under the native Stokes, physical equation and source smooth-front calibration, the common bridge theorem candidate is

$$
\boxed{\begin{aligned}
a\in D_T^c
&\iff \liminf_{n\to\infty}\mathcal A_n(a,T)<\infty\\
&\iff\sup_n\mathcal A_n(a,T)<\infty\\
&\iff\liminf_{n\to\infty}\mathcal M_n(a,T)<\infty\\
&\iff\sup_n\mathcal M_n(a,T)<\infty.
\end{aligned}}
$$

Consequently,

$$
\boxed{a\notin D_T^c
\iff \mathcal A_n(a,T)\longrightarrow+\infty
\iff \mathcal M_n(a,T)\longrightarrow+\infty.}
$$

The liminf condition means that one unbounded cutoff subsequence has bounded action; the escape condition means every sufficiently large cutoff exceeds every prescribed bound, not merely an unbounded subsequence.

### Forward implication: historical smooth-front source

An admitted graph hit at smooth a is an actual smooth solution through T by M3.1. Extend it to some S>T by actual local existence at its terminal critical trace, uniqueness, and gluing. The high-order persistence of the same datum gives the requisite smoothness up to the initial time, and the pressure gauge is matched to the historical InitialClassicalFront contract. Consume EP04's historical exact theorem initial_front_eventual_canonical_enstrophy_bound for T<S. It gives a finite constant C with \(\mathcal M_n(a,T)\le C\) eventually. Each of the finitely many earlier actual finite-dimensional paths is continuous on the compact slab, hence bounded. Finally \(\mathcal A_n\le4T\mathcal M_n^2\).

### Converse: native compactness without a global solution assumption

Suppose \(n_j\to\infty\) and \(\mathcal A_{n_j}\le B<\infty\). The actual finite-mode projected equation is

$$
u_n'+\nu Au_n=-P_n\mathcal B(u_n,u_n),\qquad u_n(0)=P_n a .
$$

Here A is the physical Stokes operator; this equation follows from the historical Galerkin coefficients and Fourier synthesis, not an assumed continuum regularity theorem. Since P_n is an orthogonal contraction in the weighted spaces and commutes with A, the homogeneous product and exact Stokes graph norm give

$$
\|u_{n_j}\|_{X_T}^2
\le \|a\|_{\dot H^{1/2}}^2+\nu^{-1}D^2 B.
$$

Extract a weakly convergent subsequence in the actual Hilbert graph. The native maximal regularity/trace estimates give uniform \(C_t\dot H^{1/2}\), \(L^2_t\dot H^{3/2}\) and \(L^2_t\dot H^{-1/2}\) derivative bounds. On any fixed finite spatial band, every scalar coefficient has uniformly bounded values and an L² time derivative bound. By the scalar AC primitive, Cauchy–Schwarz gives equicontinuity. Arzelà–Ascoli on finite bands and a countable diagonal extraction give strong convergence on every fixed band in C_t L². The remaining high frequency tail is uniformly small in spacetime L², because \(\sup_t\|u_{n_j}(t)\|_{\dot H^{1/2}}\) is bounded and the nonzero-mode weights grow. Thus the same subsequence converges strongly in L²((0,T)×T³) to the weak graph limit u.

The products \(u_{n_j}\otimes u_{n_j}\) then converge in spacetime L¹ to \(u\otimes u\), by Cauchy–Schwarz on the bilinear difference. Projected nonlinearities are uniformly bounded in L²_t dot H^(−1/2) by the action bound. For smooth solenoidal spacetime tests, P_n on the tests converges to the identity with all relevant derivative norms (or start with finite Fourier tests). The weak nonlinear limit is therefore the actual projected physical convection in distributions, and coincides with the native product using the established Fourier/Bochner calibration. The continuous linear trace and the strong initial cutoff convergence give u(0)=a. The weak derivative and Stokes residual pass to the limit in the actual graph, yielding the exact equation \(F_T(u)=E_Ta\). M3.1 supplies native regularity and R01/R02 with M4.5 supplies representation.

If only a subsequence of \(\mathcal M_n\) is bounded, use \(\mathcal A_n\le4T\mathcal M_n^2\) to reach this converse. Negating the subsequential condition gives eventual divergence; no monotonicity of the canonical sequence is asserted.

This is a reviewed mathematical route using the historical forward theorem and a newly derived converse; native Lean types and proofs remain pending.

## 2. CJ02 — exact physical Ehrenfest record charge

Use the original half-enstrophy \(e_n(t)=\|\nabla u_n(t)\|_2^2/2\), \(e_*>0\) fixed, \(q_n(t)=(1+e_n(t)/e_*)^{-1}\). Let \(M_n(t)=\max_{0\le r\le t}e_n(r)\). The original reciprocal drift has the signed nonlinear production and viscous terms from EP01/EP02. Define the record-only charge

$$
\mathscr J_n(a,T)
=\int_0^T \mathbf 1_{\{e_n(t)=M_n(t)\}}
\frac{[-q_n'(t)]_+}{q_n(t)}\,dt.
$$

For the finite-dimensional actual smooth paths, the running maximum is AC and \(M_n'=\mathbf1_{\{e_n=M_n\}}[e_n']_+\) a.e. (the same scalar identity as AB44, here in physical time). Since \([-q_n']_+/q_n=[e_n']_+/(e_*+e_n)\), the AC chain rule gives the exact identity

$$
\boxed{\mathscr J_n(a,T)
=\log\frac{e_*+M_n(T)}{e_*+e_n(0)}.}
$$

The initial canonical projection has uniformly bounded H¹ norm and converges to a. Hence boundedness and divergence of the record charges are exactly those of the canonical slab enstrophy. Combining with CJ01 gives

$$
\boxed{a\in D_T^c\iff\liminf_n\mathscr J_n(a,T)<\infty
\iff\sup_n\mathscr J_n(a,T)<\infty,}
$$

and nonadmission iff \(\mathscr J_n\to+\infty\). Unrestricted positive-part negative flux can accumulate through oscillations and is not asserted equivalent.

The original stopped premise supplies \(M_n(1/\gamma)\ge R_n\to\infty\), hence \(\mathscr J_n(1/\gamma)\to\infty\). Thus it is one sufficient provider of the exact obstructive side. Neither arbitrary record escape nor failure of uniform admission proves the stronger original pointwise stopped drift with fixed gamma. The physical observable \(q_n(t)\) is not the GGH graph observable \(q_W(\log\lambda)\) of EH01–EH05.

## 3. CJ03 — dimensional action adapter (conditional extension)

For each required d≥2, Ω=T^d or R^d and smooth finite-energy datum, use s=d/2−1, α=s+1/2 and the actual calibrated projected exhaustion. The dimension-generic target replaces the T³ action by

$$
\mathcal A_n(a,T)=\int_0^T\|u_n(t)\|_{\dot H^\alpha}^4dt .
$$

The periodic generalization needs actual finite projected dynamics and their exact energy/trace identities. For R^d use actual compatible Fourier cutoffs with low-frequency calibration, or another proved native approximation scheme. A bounded Fourier band in R^d is infinite-rank; no periodic discrete prime representation of the continuum is assumed.

Conditional proof route for the converse: uniform homogeneous action and the finite-dimensional or actual band equation give uniform homogeneous critical graph estimates. The ordinary L² energy controls the inhomogeneous low frequencies on the finite slab, so the native inhomogeneous graph bound follows from the inhomogeneous product and Stokes estimates. Extract a weak graph limit. On each bounded spatial domain a smooth cutoff, the \(L^2H^{s+1}\) and \(L^2H^{s-1}\) derivative estimates and local Rellich/Aubin–Lions compactness yield strong local spacetime L²; justify the cutoff multipliers and compactness, including d=2. A countable exhaustion identifies the physical distributional product as above. Use suitable decaying tests, uniform global L² bounds, and strong projection convergence on test functions to remove the projections; prove the tail terms rather than treating local L² as global convergence on R^d. Exact trace and projected equation yield the native graph hit.

For the other direction, take an admitted actual reference u and project it to v_n=P_nu. With compatible actual weighted graph convergence and homogeneous L⁴ convergence, its projected defect is
\(P_n(\mathcal B(v_n,v_n)-\mathcal B(u,u))\to0\)
in L² dot H^(s−1). The difference from the actual projected evolution has zero initial mismatch. The finite-horizon stopped error estimate of M4.4f applies with the additional projection: it is contractive and commutes with the pivot pairing for band-supported differences. Uniform reference action and vanishing defect give uniform critical action of the approximants. This requires actual existence of the projected family over the slab and uniform cutoff compatibility; it cannot be inferred merely from the three-dimensional root or named dimensional extension.

Thus the general candidate is the same action bounded-subsequence/escape equivalence as CJ01, conditional on the dimension/domain approximation adapter. The enstrophy record identity as an admission detector is scoped to T³; in dimensions with critical order greater than one it is not sufficient just to reuse the H¹ observable. The Euclidean native projected-family and compactness obligations are not yet formalized.

## 4. Two hypothesized closure edges

### CJ-C — constructive closure hypothesis

$$
\boxed{\mathsf H_C:\quad
\forall d,\Omega,\nu,a\in S,T>0,\quad
\liminf_{n\to\infty}\mathcal A_n(a,T)<\infty .}
$$

A constructive proof is to produce an independently controlled finite upper bound along an unbounded subsequence of the actual cutoff family, from the principal inputs and native estimates. It must not depend on assuming that a global solution exists. Under CJ03, R01/R02 and horizon compatibility, this implies exact-datum coverage at every required horizon, hence M7 GGH_C. Equivalent providers include an actual arithmetic certificate via CE08, or the pre-existing AB63/AB64 Osgood route. Where C3 supplies an independently matching regular tail at the fixed original datum cutoff, it suffices to construct the verified regular prefix at an adequate fixed horizon. No dimensional or same-trajectory tail premise is inferred just from the word QFB.

### CJ-O — obstructive closure hypothesis

$$
\boxed{\mathsf H_O:\quad
\exists d,\Omega,\nu,a\in S,T>0,\quad
\mathcal A_n(a,T)\longrightarrow+\infty .}
$$

This requires one fixed actual smooth datum and an actual finite slab, with eventual all-cutoff escape. Under CJ03, it gives a missing datum; DU01, EH03/EH04 and EP08 as applicable supply an accessible radial endpoint, hence M8 GGH_O. In the original periodic T³ context one may instead establish eventual enstrophy escape, or the exact physical record-charge divergence. EP01's original StoppedCommutatorBound is a stronger sufficient provider; no stopped witness is yet established.

With native calibration the exact junction gives the complementary outcome diagram

$$
\boxed{\begin{aligned}
\mathsf H_C&\Longleftrightarrow\mathrm{GGH_C},\\
\mathsf H_O&\Longleftrightarrow\mathrm{GGH_O},\\
\mathsf H_C&\Longleftrightarrow\neg\mathsf H_O.
\end{aligned}}
$$

These hypotheses are explicit equivalent formulations of the existing coverage problem, not additional independent conjectures. Neither is asserted true. The stronger particular sufficient stopped-drift premise is not the logical negation of the stronger sufficient constructive estimates by itself. A failed computation, lack of a successful reference in a finite search or failure to prove an upper bound is not an actual escape witness.

## 5. Relation to principal inputs

C1/D1: only after exact domain equivalence is proved may a proposition-level conclusion transfer between matched domains; no automatic higher-dimensional or same-datum transfer. C2/D2: prime valuation coordinates on T^d represent the actual signed finite projected convolution and can be used to seek estimates. They do not prove bounds. C3/D3: independently justified same-datum prefix/tail composition, alternative to all-horizon coverage. C4/D4: provides the critical small seed and hence the DU01 radial initial interval. EP01–EP09: the original physical-time obstruction is a concrete sufficient witness route for CJ-O. Preserve the common M1–M6 tree independent of these competing hypotheses.

## 6. Edge register and evidence

| Index | Name | State |
| --- | --- | --- |
| CJ01 | `GGH_CANONICAL_GALERKIN_ADMISSION_JUNCTION_T3` | B_TIER_DERIVED_NATIVE_FORMALIZATION_OPEN |
| CJ02 | `GGH_PHYSICAL_EHRENFEST_RECORD_CHARGE_JUNCTION_T3` | B_TIER_DERIVED_NATIVE_FORMALIZATION_OPEN |
| CJ03 | `GGH_DIMENSIONAL_CANONICAL_ACTION_JUNCTION` | B_TIER_CONDITIONAL_GENERALIZATION_APPROXIMATION_ADAPTER_OPEN |
| CJ-C | `GGH_CONSTRUCTIVE_CANONICAL_ACTION_CLOSURE_HYPOTHESIS` | OPEN_NO_PROVIDER_PROVED |
| CJ-O | `GGH_OBSTRUCTIVE_CANONICAL_ACTION_ESCAPE_HYPOTHESIS` | OPEN_NO_WITNESS_PROVED |

| Exact pinned source | Role |
| --- | --- |
| [`cutoffModes`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Galerkin.lean#L32) | Nonzero spherical integer Fourier cutoff. |
| [`galerkinRhs`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Galerkin.lean#L72) | Signed finite projected evolution. |
| [`GalerkinSolution`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Galerkin.lean#L83) | Actual coefficients, support, constraints and initial Fourier trace. |
| [`canonicalGalerkinSolution`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CanonicalGalerkin.lean#L15) | One canonical family at the same fixed smooth datum and viscosity. |
| [`GalerkinSolution.coefficientEnergy_identity`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinEnergy.lean#L211) | Actual finite-dimensional L2 energy identity. |
| [`GalerkinSolution.coefficientEnstrophy_identity`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/EnstrophyInequality.lean#L86) | Native signed enstrophy production. |
| [`initial_front_eventual_canonical_enstrophy_bound`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/EventualEnstrophyBound.lean#L73) | Actual smooth front extending strictly beyond a slab gives eventual uniform canonical enstrophy. |
| [`stopped_slab_sup_tendsto_atTop`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabSupremum.lean#L78) | Original stopped premise implies divergent canonical slab enstrophy. |
| [`EHRENFEST_OBSTRUCTION`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Root.lean) | Conditional stopped premise implies not NSE_B. |

Historical exact source `b730e52ca1e4a661a83a09110378db542455097b`, run [44651224180](https://github.com/randogelist/Methboke/actions/runs/44651224180) provides conditional root and forward smooth-front enstrophy theorem; see [physical source index](EHRENFEST_T3_PHYSICAL_INDEX.json). This record does not create new theorem evidence.

The five CJ edges are additive: two common mathematical bridge candidates, one conditional dimensional adapter, two open conjectural closure edges. Preserve original 48 canonical targets, 23 supporting endpoints, eight CE edges, six EP source lanes and three EP adapter candidates. Zero newly verified endpoints. No new independent coverage problems. No Lean/Lake/kernel run, hash calculation, workflow adoption, final certification or evidence promotion. Macro goal and WR05C native batch unchanged.

[Machine-readable junction register](CONJECTURAL_CLOSURE_JUNCTION.json) · [Constructive entrypoints](CONSTRUCTIVE_ENTRYPOINTS.md) · [Original periodic Ehrenfest](EHRENFEST_T3_PHYSICAL_INDEX.md)

**Native source references:** extracted module links now resolve to [LeanCutout/](../LeanCutout/README.md). Exact upstream source identities remain in [the cutout manifest](../LeanCutout/MANIFEST.json) and the machine-readable source records; historical audit links remain unchanged. Extracted source is not newly verified.

## XRegular source supplement

The [periodic action candidate](../PriorityBase/CanonicalIdentities/XRegular.lean) and [endpoint amendment notes](X_REGULAR_AMENDMENTS.txt) address the ordinary lifetime part of CJ01 and the conditional comparison in CJ03. Native admission, record-charge calibration, and the two terminal hypotheses retain their registered status. No new pass is recorded.
