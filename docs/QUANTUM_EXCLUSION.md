# MMSM and QUANTUM_EXCLUSION

**Status: B-Tier specification and prepared, uncompiled Lean source.** The
package's main anchors are `MMSM` and `QUANTUM_EXCLUSION`. Its mathematical goal
remains `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`. The new anchor identifies physical
regularity and its exceptional measure, then exposes the additional condition
needed for full selected GGH admission.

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
equation. Identifying that trajectory class is a native provider obligation.

Choose a centered, full-support Gaussian probability law $\mu_{d,\Omega}$
on the Borel data space **before** choosing viscosity, horizon, or certificate
budget. The generic Lean interface accepts a probability measure; construction
of this prescribed native Gaussian remains separate. Fractional Sobolev
exponents below do not change the integer dimension of the spatial domain.

## 2. The regularity domain

For a maximal classical trajectory $u_a$, let $T_{\max}(a)$ be its lifespan.
Natural-number index $n$ represents the positive horizon $h_n=n+1$. Set

$$
A_{\nu,d,\Omega,n}(a)=\nu^{-3}
\int_0^{\min(h_n,T_{\max}(a))}
\|u_a(t)\|_{\dot H^{(d-1)/2}(\Omega)}^4\,dt
\quad\in[0,\infty].
$$

At a finite maximal endpoint, this is an improper integral. The native
continuation argument must prove divergence when $T_{\max}\le h_n$; assigning
infinity by convention would not prove the action criterion. The intended
analytical input is

$$
A_n(a)<\infty\quad\Longleftrightarrow\quad T_{\max}(a)>h_n.
\tag{QE-PDE}
$$

Its standard route uses $\dot H^{(d-1)/2}\hookrightarrow L^{2d}$ and the
Serrin pair $L_t^4L_x^{2d}$, whose exponents satisfy
$2/4+d/(2d)=1$. The dimension-general criterion is recalled in
[Yamazaki, §1.1](https://ems.press/content/serial-article-files/38732?nt=1).
The precise local theory, periodic version, measurability, and native solution
identification must be connected to the package explicitly.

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

Write $A_\infty$ for the selected global GGH trace image. Native soundness
gives $A_\infty\subseteq\mathrm{REGULAR}_\nu$. Supply the exact action-domain
identification and the separate representation-gap estimate

$$
\mathcal R^{QE}=\mathrm{REGULAR}_\nu,\qquad
\mu(\mathcal R^{QE}\setminus A_\infty)=0.
\tag{QE-GGH}
$$

Together with $\delta=0$, these imply $\mu(A_\infty)=1$, the existing
`CoverageRoute`. Conversely, sound measurable full selected admission forces
both the physical exception and representation gap to be null. The bridge
therefore preserves both obligations instead of identifying them.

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

| Layer | Prepared source or specification | Remaining native input |
|---|---|---|
| `Core.lean` | `ActionProfile`, `finiteRegularity`, `regularityDomain`, `badSet` | Actual PDE action and exact regularity identification |
| `Measure.lean` | `exclusionMeasure`, `defect`, `ZeroDefect`, `QUANTUM_EXCLUSION` | Prescribed fixed Gaussian and zero-defect estimate |
| `Certificates.lean` | Finite prefixes, exact exhaustion, mass assembly | Sound complete native certificates and full horizon mass |
| `MMSMBridge.lean` | Physical exclusion and representation-gap bridge | Native soundness, selected-event measurability, null gap |
| Gaussian route above | Conditional finite-observation derivation | Native Hilbert realization, certificates, quantitative bounds |

All Lean declarations are under `BTierLeanTreeMirror.QUANTUM_EXCLUSION`, except
the all-cell endpoints under `BTierLeanTreeMirror.MMSM`. They are imported by
the package aggregate. Static source preparation does not establish a native
work pass, final certification, database admission, or a compiled theorem
binary. The analytical and compilation obligations remain explicit.
