# MMSM and QUANTUM_EXCLUSION

**MMSM is conditionally closed under `CX_quantum_exclusion`.**
[`PW.equivalence`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic/PW/main.lean) proves the all-dimensional equivalence
for a fixed law family and the native flows. The [native work pass](../endpoints/MMSM_ENDPOINTS.md#native-evidence)
covers the conditional theorem. The zero-defect estimate remains open.

## 1. Data, dynamics, and the fixed law

For every finite integer dimension $d\ge2$, use the registered unforced
incompressible Navier–Stokes problem with viscosity $\nu>0$, and specify

$$
X_{d,\mathbb T}=C^\infty_{\sigma,0}(\mathbb T^d;\mathbb R^d),\qquad
X_{d,\mathbb R}=\mathcal S_\sigma(\mathbb R^d;\mathbb R^d).
$$

Here $\sigma$ means divergence-free, and the torus subscript $0$ specifies
zero spatial mean. On the whole space, Schwartz regularity is an initial-data
condition; the trajectory class must allow the spatial tails produced by the
equation. The native [regularity predicate](../PriorityBase/MMSMPhysical/MMSMPhysical/Spine/Carrier.lean)
uses `ModifiedNSE.Periodic.Regular` and `ModifiedNSE.Euclidean.Regular`.

Choose a centered, full-support Gaussian probability law $\mu_{d,\Omega}$
on the Borel data space **before** choosing viscosity, horizon, or certificate
budget. The native [`coupledLaws`](../PriorityBase/MMSMPhysical/MMSMPhysical/WholeThree/Spine/Law.lean) family
uses the registered periodic Gaussian and its dense-range linear image in
dimension three. It uses the [rapid sampler](../PriorityBase/MMSMPhysical/MMSMPhysical/CXCore/Spine/Synthesis.lean)
in other dimensions.

## 2. The regularity domain

For a maximal classical trajectory $u_a$, let $T_{\max}(a)$ be its lifespan.
Natural-number index $n$ represents the positive horizon $h_n=n+1$. Set

$$
A_{\nu,d,\Omega,n}(a)=\nu^{-3}
\int_0^{\min(h_n,T_{\max}(a))}
\|u_a(t)\|_{\dot H^{(d-1)/2}(\Omega)}^4\,dt
\quad\in[0,\infty].
$$

At a finite maximal endpoint this is an improper integral.
[`LocalAnalysis.finite_action`](../PriorityBase/MMSMPhysical/MMSMPhysical/CXCore/main.lean), applied to `PW.analysis`,
gives the exact criterion, including failure at equality.

$$
A_n(a)<\infty\quad\Longleftrightarrow\quad T_{\max}(a)>h_n.
\tag{QE-PDE}
$$

Its standard route uses $\dot H^{(d-1)/2}\hookrightarrow L^{2d}$ and the
Serrin pair $L_t^4L_x^{2d}$, whose exponents satisfy
$2/4+d/(2d)=1$. The dimension-general criterion is recalled in
[Yamazaki, §1.1](https://ems.press/content/serial-article-files/38732?nt=1).
The native proof uses the restart criterion. The [action](../PriorityBase/MMSMQuantumExclusion/MMSMQuantumExclusion/Spine/Action.lean)
integrates over the active part of the window, with no infinity assigned
by convention.

Define

$$
\mathcal R^{QE}_{\nu,d,\Omega}
=\bigcap_{n\ge0}\{a:A_n(a)<\infty\},\qquad
\mathcal B^{QE}=X\setminus\mathcal R^{QE}.
\tag{QE-DOMAIN}
$$

With `(QE-PDE)`, this is exactly ordinary global regularity. Without that
identification, the Lean definition is the domain of finite action on every
indexed horizon. It does not assert an NSE solution exists for every datum.
Neither this domain nor the PDE depends on the choice of probability law.

For three-dimensional unforced finite-energy data, the total action
$\mathcal F_\nu(a)=\nu^{-3}\int_0^{T_{\max}}\|u_a\|_{\dot H^1}^4dt$
is a useful stronger formulation once the global tail estimate is supplied;
the Euclidean asymptotic theory is developed by
[Gallagher–Iftimie–Planchon](https://www.numdam.org/item/10.5802/aif.1983.pdf).
The all-dimensional package uses finite horizons. In particular, global
regularity is not silently identified with finite total action in $d\ge5$.

## 3. The exceptional measure and named theorem

The action $\mathcal F_\nu(a)$ is an extended nonnegative value assigned to
one datum. The measure of exceptional data is instead

$$
\beta(E)=\mu(E\cap\mathcal B^{QE}),\qquad
\delta=\beta(X)=\mu(\mathcal B^{QE}).
\tag{QE-MEASURE}
$$

For measurable finite-action events, $\beta$ is a finite measure with
$\beta\le\mu$. The named equivalence is

$$
\boxed{\texttt{QUANTUM\_EXCLUSION}:\quad
\beta=0\ \Longleftrightarrow\ \delta=0
\ \Longleftrightarrow\ \mu(\mathcal R^{QE})=1.}
\tag{QE-EQUIVALENCE}
$$

This equivalence is the structural theorem. **Proving $\delta=0$ for the
prescribed native law is the remaining zero-defect closure goal.** Naming the
equivalence does not discharge that goal. A null exceptional set can be
nonempty; no claim about every smooth datum or computational unattainability
follows. Here “zero density” means zero measure under the specified law, with
no implicit infinite-dimensional Lebesgue measure.

The named Lean theorem also includes the equivalent condition
$\forall n,\ \mu\{a:A_n(a)=\infty\}=0$, using the countable union of
finite-horizon failure events.

For $B_n=\{A_n=\infty\}$, the physical horizon ordering gives
$B_n\uparrow\mathcal B^{QE}$. Standard measure continuity then yields

$$
\delta=\lim_{n\to\infty}\lim_{M\to\infty}\mu\{A_n>M\}.
\tag{QE-TAIL}
$$

The cutoff limit is taken first at each fixed horizon. Reversing the order can
count unbounded accumulation at infinite time even when every finite-horizon
action is finite. This tail-limit representation is a paper-level consequence;
the current Lean core packages the domain and restricted measure directly.

## 4. Countable certificates and exact mass exhaustion

Let $U_{n,j}$ be measurable certificate regions, sound and complete for a
fixed horizon:

$$
\bigcup_jU_{n,j}=\{a:A_n(a)<\infty\},\qquad
D_{n,N}=\bigcup_{j\le N}U_{n,j}.
$$

The equality is an explicit interface. Soundness alone gives only containment.
Assume also that the horizon regions decrease with $n$. Then

$$
\mathcal R^{QE}=\bigcap_n\bigcup_ND_{n,N},\qquad
\mu(\mathcal R^{QE})=\inf_n\sup_N\mu(D_{n,N}),
$$

and consequently

$$
\delta=\lim_n\lim_N[1-\mu(D_{n,N})],\qquad
\delta=0\ \Longleftrightarrow\
\forall n,\ \sup_N\mu(D_{n,N})=1.
\tag{QE-CERTIFICATES}
$$

Enumerating finite certificates does not prove that their masses approach one.
Completeness, the fixed-law probability estimate, and any effective rate have
different obligations. The abstract prefix sets, exhaustion, and mass assembly
are prepared in `Certificates.lean`; no native numerical integrator or complete
computable certificate search is supplied.

## 5. Gaussian finite-observation route

This subsection is a **paper-level conditional construction**, not a current
Lean implementation. Embed the data continuously into a separable Hilbert
space $H$, for example a sufficiently regular Sobolev space in which the
finite-horizon solution map is continuous. The pushed-forward fixed Gaussian
must have trace-class covariance $C$. Hilbert Gaussian second moments and
covariance are described in [Hairer, Proposition 4.17](https://hairer.org/notes/SPDEs.pdf);
general conditioning is treated by
[Owhadi–Scovel](https://arxiv.org/abs/1506.04208).

Using covariance eigen-coordinates, write
$a=m_N(Z_N)+\eta_N$, with $Z_N$ standard finite-dimensional Gaussian,
$\eta_N$ independent, and
$t_N=\mathbb E\|\eta_N\|_H^2\to0$. Require the coordinate projections
$m_N(Z_N)\to a$ almost surely. Suppose the complete certificate family is
made of relative balls $U_{n,j}=X\cap B_H(c_{n,j},R_{n,j})$. Define

$$
r_{n,N}(z)=\max_{j\le N}
\bigl(R_{n,j}-\|m_N(z)-c_{n,j}\|_H\bigr)_+,
$$

$$
\mathfrak D(n,N)=\int\min\!\left(1,\frac{t_N}{r_{n,N}(z)^2}\right)
\,d\gamma_N(z),
$$

with integrand one whenever the radius is zero, including $0/0$.
Conditional Markov bounds give
$\mu(B_n)\le\mathfrak D(n,N)$. For a datum regular through horizon $h_n$, one fixed certificate
has a positive margin; projection convergence makes the integrand tend to
zero. Boundedness by one gives $\limsup_N\mathfrak D(n,N)\le\mu(B_n)$,
so

$$
\lim_N\mathfrak D(n,N)=\mu(B_n),\qquad
\delta=\lim_n\lim_N\mathfrak D(n,N).
$$

This constructs an exact limiting defect functional under the listed
hypotheses. It does not prove the defect is zero, make the limits effective,
or establish that the chosen certificate balls can be generated algorithmically.

## 6. The MMSM bridge

Write $A_\infty$ for the selected global GGH trace image. For a general
model, the bridge requires both physical zero defect and a null
regular-to-selected gap. The native `trace_eq` and `action_eq` theorems
give a stronger deterministic identity.

$$
A_\infty=\mathrm{REGULAR}_\nu=\mathcal R^{QE},\qquad
\mathcal R^{QE}\setminus A_\infty=\varnothing.
\tag{QE-GGH}
$$

Consequently $\mu(A_\infty)=1$ if and only if $\delta=0$ for this model.
For unconditional closure one must establish $\mu\{a:T_{\max}(a)\le n+1\}=0$
at each horizon for every case and each positive viscosity.

`MMSMBridge.lean` exposes `coverage_of_quantum_exclusion` and
`frontier_iff_quantum_exclusion_and_null_gap`. Its all-cell endpoints
`MMSM_of_quantum_exclusion` and
`MMSM_iff_quantum_exclusion_and_null_gap` retain the law indexed only by
dimension and domain. The conclusions hold for every viscosity separately;
a single common null exceptional set for all real viscosities needs another
argument. A theorem in one domain or dimension does not automatically transfer
to another.

## 7. Geometry and evidence boundaries

When finite-horizon certificate regions are open, $\mathcal R^{QE}$ is a
$G_\delta$. Under zero defect and full support, it is dense and comeagre.
These topological consequences are distinct from linearity: the regularity
domain is not thereby a vector or Hilbert space. If a separate construction
provides a measurable Hilbert section $J\subset X$ with $\mu(J)=1$, then
$J\cap\mathcal R^{QE}$ has full measure under zero defect, but need not be
linear. That optional section is not constructed in this package revision.

| Layer | Native status |
|---|---|
| Action and continuation | `PW.analysis` identifies finite action with strict survival. |
| Fixed-law exclusion | The Gaussian family is constructed. Zero defect is the explicit CX premise. |
| Selected GGH traces | Measurability and equality with the regularity domain hold before CX. |
| Certificates and finite observations | Optional routes to a proof of zero defect still require probability estimates. |

The generic interfaces live in `BTierLeanTreeMirror`. The physical construction
and conditional theorem live in `MMSMPhysical`. The work pass is scoped to
the [recorded revision](../endpoints/MMSM_ENDPOINTS.md#native-evidence).
