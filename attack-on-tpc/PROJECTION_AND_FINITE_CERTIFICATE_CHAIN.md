# Projection and finite-certificate closure chain

Classification: B-Tier conditional source development. The new declarations below
are prepared for native work checking; this note does not report a Lean pass,
kernel audit, final certification, or an unconditional proof of TPC.

This continues [the compensated Hilbert projection note](AHVRPNT_TPC_COMPENSATED_HILBERT_PROJECTION.md)
and [the project axiom atlas](PROJECT_AXIOM_CLOSURE_ATLAS.md). The continuation makes
the projection route two-sided by allowing an exhaustive Fourier budget. It also
turns the finite shifted-moment condition into a literal rational certificate.

## 1. The closure chain and its background

Let `A` satisfy `ExactRatioReadout A`, let `L : PositiveCosineL2Realization`,
and retain the explicit `CircleCoefficientIdentity A`. Write
`P N k = concreteProjectedResidual L A N k`. The proposed source statements give

\[
\begin{aligned}
\mathrm{TPC}
&\Longleftrightarrow \operatorname{WeightedTailExhaustion}(A)\\
&\Longleftrightarrow \forall R\,\exists N,k,\quad b_R<P_{N,k}\\
&\Longleftrightarrow \forall R\,\exists N,\quad b_R<P_{N,N}\\
&\Longleftrightarrow \text{there exists a capture schedule}\\
&\Longleftrightarrow \text{cofinal rational margin certificates}.
\end{aligned}
\]

Here \(b_R=\operatorname{prefixBound}(A,R)\). Under the already registered
master-family Grand RH endpoint, each node is also equivalent to
`JointProjectCertificate A masterFamily`. Without that endpoint, the joint
certificate is equivalent to **TPC together with** master-family Grand RH.
The project-side hypothesis must be retained when moving between these forms.

The registered concrete instance appears in
[ConjecturalProjectionAdmitted.lean](AttackOnTPC/ConjecturalProjectionAdmitted.lean).
Its predicates are `HilbertProjectionClosure`, `FullBudgetProjectionClosure`,
and `ProjectionCaptureClosure`. Its two-sided links are:

| Link | Prepared declaration |
|---|---|
| TPC ↔ concrete projection excess | `TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION` |
| TPC ↔ full diagonal budget | `TPC_IFF_REGISTERED_FULL_BUDGET` |
| Projection ↔ full diagonal budget | `HILBERT_PROJECTION_IFF_FULL_BUDGET` |
| Projection ↔ existence of a capture schedule | `HILBERT_PROJECTION_IFF_CAPTURE_SCHEDULE` |
| Projection ↔ joint master certificate | `HILBERT_PROJECTION_IFF_MASTER_JOINT` |
| Projection ↔ ordered Weil margin | `HILBERT_PROJECTION_IFF_ORDERED_WEIL_MARGIN` |
| Projection ↔ cofinal rational certificates | `HILBERT_PROJECTION_IFF_RATIONAL_CERTIFICATES` |
| Rational certificates ↔ actual finite Weil margins | `REGISTERED_RATIONAL_IFF_WEIL_FINITE_MARGIN` |
| TPC ↔ the assembled projection network | `TPC_IFF_REGISTERED_PROJECTION_NETWORK` |

These are equivalence receivers. An assertion that any growth node actually
holds requires a witness; Section 7 identifies the inherited admission used
for the registered witness.

## 2. Weighted exhaustion keeps the qualitative TPC strength

For an exact readout the prime gate is the literal prime indicator. Set

\[
\begin{aligned}
a_n&=\mathbf1_{\{n,n+2\text{ prime}\}}\log n\log(n+2),\\
C_N&=\operatorname{weightedCorrelation}(A,N)=\sum_{n<N-1}a_n,\\
b_R&=\operatorname{prefixBound}(A,R)=\sum_{n<R}a_n.
\end{aligned}
\]

Natural subtraction is used in the definition of \(C_N\); equivalently it
counts pairs with \(n+2\le N\). In particular, \(b_R=C_{R+1}\).
The predicate `WeightedTailExhaustion A` says
\(\forall R\,\exists N,\ b_R<C_N\). Positivity of each actual twin weight
makes this exactly the existence of twins beyond every finite prefix.
It asks for no asymptotic density, positive linear correlation, or prescribed
rate of growth. The source theorem is `TPC_IFF_WEIGHTED_TAIL_EXHAUSTION` in
[ConjecturalClosureExtensions.lean](AttackOnTPC/ConjecturalClosureExtensions.lean).

## 3. A fixed positive-cosine Hilbert space with exact finite capture

The receiving construction in
[ConjecturalHilbertProjection.lean](AttackOnTPC/ConjecturalHilbertProjection.lean)
uses one fixed region and one fixed Fourier dictionary:

\[
\begin{gathered}
w(\alpha)=\cos(4\pi\alpha),\qquad
E=[0,1]\cap\{\alpha:w(\alpha)\ge0\},\\
d\mu=\mathbf1_Ew(\alpha)\,d\alpha,\qquad
H=L^2(\mu;\mathbb C),\qquad e_n(\alpha)=e^{2\pi i n\alpha},\\
V_k=\operatorname{span}_{\mathbb C}\{e_0,\ldots,e_k\},\qquad
S_N=\sum_{n=0}^{N}\operatorname{primeGate}(A,n)\log n\,e_n.
\end{gathered}
\]

The literal Lean space is `PositiveCosineLp`; the measure is
`positiveCosineMeasure`, and `concreteFourierDictionary` maps each Fourier
mode into its actual L² equivalence class. Neither the region nor dictionary
depends on the primes or the cutoff. The section has dimension at most \(k+1\).
Finite-dimensional completeness supplies its orthogonal projection; no
invertibility assumption on a chosen Gram matrix is needed.

Retain the entire signed complement

\[
B_N=\int_{[0,1]\setminus E}w(\alpha)|S_N(\alpha)|^2\,d\alpha,
\quad
P_{N,k}=B_N+\|\Pi_{V_k}S_N\|_H^2,
\quad
\mathcal E_{N,k}=\|S_N-\Pi_{V_k}S_N\|_H^2.
\]

All negative-cosine contributions remain in \(B_N\). The circle coefficient
identity, the integral partition, and Hilbert-space Pythagoras give

\[
\boxed{C_N=P_{N,k}+\mathcal E_{N,k},\qquad
\mathcal E_{N,k}\ge0,\qquad P_{N,k}\le C_N.}
\]

These are `HILBERT_FOURIER_PYTHAGORAS`,
`HILBERT_CORRELATION_DECOMPOSITION`, and `HILBERT_PROJECTION_LOWER_BOUND`.
Since \(S_N\) is itself a finite Fourier polynomial,

\[
\boxed{k\ge N\Longrightarrow\Pi_{V_k}S_N=S_N
\Longrightarrow \mathcal E_{N,k}=0
\Longrightarrow P_{N,k}=C_N.}
\]

The concrete declarations are `CONCRETE_L2_CAPTURE_OF_BUDGET` and
`CONCRETE_L2_DIAGONAL_CAPTURE`. The registered forms are
`REGISTERED_L2_CAPTURE_OF_BUDGET` and `REGISTERED_L2_DIAGONAL_CAPTURE`.
This exact diagonal capture supplies the converse needed for
`TPC_IFF_CONCRETE_L2_PROJECTION`. It needs neither a density theorem nor a
uniform estimate as \(N\) grows.

The earlier note's small collection of major-arc cell models remains a useful
one-sided criterion. This new fixed Fourier dictionary is a different,
exhaustive construction. TPC alone still does not imply unbounded residuals
for an arbitrarily prescribed fixed-rank projection.

## 4. Capture schedules expose the remaining approximation obligation

[ConjecturalProjectionCore.lean](AttackOnTPC/ConjecturalProjectionCore.lean)
separates three properties: `ProjectionLowerBound`,
`PointwiseProjectionCapture`, and `CofinalProjectionExcess`. Its main receiver,
`TPC_IFF_PROJECTION_EXCESS`, assumes the first two and identifies the third
with TPC. `TPC_IFF_PROJECTION_EXCESS_OF_FINITE_CAPTURE` specializes it to
exact finite capture, as supplied by the Fourier construction.

For cutoff and budget functions \(N(R),k(R):\mathbb N\to\mathbb N\),
`ScheduledErrorCapture` is the explicit inequality

\[
\forall R,\qquad
\mathcal E_{N(R),k(R)}<C_{N(R)}-b_R.
\]

It is algebraically equivalent to \(P_{N(R),k(R)}>b_R\), as recorded by
`SCHEDULED_EXCESS_IFF_ERROR_CAPTURE`. The theorem
`TPC_IFF_EXISTS_CAPTURE_SCHEDULE` quantifies over both schedules.
Classical choice selects a cutoff beating each prefix when TPC holds;
choosing \(k(R)=N(R)\) then makes the error exactly zero. This supplies
existence, not an effective cutoff bound or a prescribed low-budget schedule.

For a cheaper chosen budget, the displayed error inequality is the precise
additional target. Pointwise convergence alone does not justify substituting
an arbitrary moving schedule \((N(R),k(R))\). The module also provides
`TPC_IFF_PROJECTION_EXCESS_OF_ERROR_DECOMPOSITION` for any explicit
decomposition \(C_N=P_{N,k}+E_{N,k}\), with \(E_{N,k}\ge0\) and
\(E_{N,k}\to0\) for each fixed \(N\).

## 5. Fixed-window rational certificates

[ConjecturalFiniteWitness.lean](AttackOnTPC/ConjecturalFiniteWitness.lean)
uses the actual shifted Hausdorff atoms:

\[
x_n=1-\frac1{\max(n,2)},\qquad
u_n=2^{-n}\mathbf1_{\{n,n+2\text{ prime}\}},\qquad
F(R,N,k)=\sum_{n=0}^{N}u_n(x_n^k-x_R^k).
\]

Every quantity here is rational. `rationalFiniteMargin R N k` is this exact
expression, and `RATIONAL_FINITE_MARGIN_CAST` identifies its real cast with
`finiteMargin A R N k` for every exact readout. This transports the actual
finite Weil margin, rather than introducing an unrelated moment model.
Here \(N\) bounds the first member of a pair; the weighted correlation's
cutoff bounds the second member.

For \(2\le R\le N\), the source statements are

\[
\begin{aligned}
\exists k\ge1,\ F(R,N,k)>0
&\Longleftrightarrow
\exists n,\ R<n\le N\ \land\ n,n+2\text{ prime},\\
\mathrm{TPC}
&\Longleftrightarrow
\forall R\ge2\,\exists N\ge R\,\exists k\ge1,\ F(R,N,k)>0.
\end{aligned}
\]

The declarations are `FINITE_MARGIN_IFF_TWIN_IN_WINDOW`,
`RATIONAL_CERTIFICATE_IFF_TWIN_IN_WINDOW`, and
`TPC_IFF_COFINAL_RATIONAL_MARGIN_CERTIFICATES`.
`RationalMarginCertificate R N k` means \(k\ge1\) and \(F(R,N,k)>0\).
`checkRationalMargin` decides this finite proposition; its interpretation and
soundness are `CHECK_RATIONAL_MARGIN_IFF` and `CHECK_RATIONAL_MARGIN_SOUND`.
The checker explicitly computes the literal primality predicates and rational
arithmetic. It does not decide the cofinal existence statement.

The source includes the exact sample values \(F(3,5,1)=1/240\) and
\(F(5,10,1)=-1/60\). These are prepared source examples, not reported local
execution results. A negative test at a single exponent is inconclusive about
other exponents; even an empty finite window says nothing about all later
windows. `NOT_TPC_IFF_RATIONAL_BARRIER` requires a single threshold blocking
**every** later cutoff and **every** positive exponent.

### A deterministic exponent, on paper only

For \(2\le R\le N\), the single integer \(K=R^2(N+2)\) suffices for the
fixed-window equivalence. Suppose \(R<n\le N\) is a twin and set
\(q=x_R\), \(x=x_n\). Then
\(0<x\), \(q/x\le1-R^{-2}\), \(u_n\ge2^{-N}\), and
\(\sum_{j=0}^{N}u_j\le\sum_{j\ge0}2^{-j}=2\).
For \(0\le a<1\), induction gives
\((1-a)^m\le(1+ma)^{-1}\), so

\[
(q/x)^K\le\bigl((1-R^{-2})^{R^2}\bigr)^{N+2}
\le2^{-(N+2)}.
\]

Retaining the chosen atom in the positive moment and bounding the entire
negative threshold budget yields

\[
F(R,N,K)\ge x^K\bigl(2^{-N}-2\cdot2^{-(N+2)}\bigr)
=x^K2^{-(N+1)}>0.
\]

The converse follows because every surviving term is nonpositive when the
window contains no twin. This exponent bound is recorded for later
formalization; no Lean theorem in this batch asserts it, and no registered
closure receiver depends on it. It removes the exponent search for a given
finite window on paper, while leaving the unbounded supply of windows open.

## 6. The quantitative link to the same project master family

[ConjecturalClosureJoint.lean](AttackOnTPC/ConjecturalClosureJoint.lean)
uses an optional zero probe of a specified `LanglandsFamily F`. Its defect is
zero for the empty probe and \(|\Re\rho-1/2|\) for a nontrivial zero probe.
Writing \(U_R(X)\) for `unifiedMargin A R X` and \(T(X)\) for
`finiteTrace A X`, the joint condition is

\[
\forall R\,\exists X\,\forall z,\qquad
0\le U_R(X)-(R+1)(1+|T(X)|)\operatorname{defect}(z).
\]

The empty probe recovers the unified trace certificate; the growing penalty
excludes a fixed positive zero defect. Thus
`JOINT_CERTIFICATE_IFF_TPC_AND_GRAND` identifies the condition with
\(\mathrm{TPC}\land\operatorname{GRAND\_RH\_PLUS}(F)\), for exact \(A\).
`TPC_IFF_REGISTERED_MASTER_JOINT` uses the project's already registered
`REGISTERED_MASTER_GRAND_RH` for the precise `masterFamily`.

[ConjecturalClosureLanglands.lean](AttackOnTPC/ConjecturalClosureLanglands.lean)
then replaces this same-family project factor by its existing equivalent
nodes: all-slope/cofinal QQRH, Cayley zero loss/saturation/unit-energy,
PLSI conservation, AHVRPNT universal resolvent exhaustion, finite arithmetic
bounds, inverse energy, Hardy approximation, Gram closure, Jensen closure,
and global/local PLSI. The arithmetic and local adapters are the actual master
package's adapters. No equality with the older `Hypothesized` family is assumed.
`PROJECTION_EXCESS_IFF_MASTER_JOINT` and `CAPTURE_SCHEDULE_IFF_MASTER_JOINT`
in [ConjecturalProjectionProject.lean](AttackOnTPC/ConjecturalProjectionProject.lean)
attach the new projection and schedule nodes to this joint certificate.

## 7. Admission boundary and source provenance

The one new admission is
`ProjectionAdmitted.AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION`.
Its type `PositiveCosineL2Realization` contains only three classical analytic
obligations: Fourier modes belong to the stated L² space, every finite complex
Fourier polynomial satisfies its weighted norm identity, and the circle
integral partitions into the positive region and signed complement.
The norm statement is for arbitrary coefficients. This package has no
prime-pair growth, positive margin, or TPC field.

The generic Hilbert and rational modules introduce no research axioms.
The registered wrapper receives readout exactness and the circle identity
from the existing classical arc package, with principal-strip RH supplied
through the already registered native QQRH endpoint. The ordered Weil link
also uses the standing AHVRPNT input, zero-kernel summability, and the band
explicit formula. These inputs establish representation and equivalences.

The first growth assertion in the new wrapper,
`REGISTERED_L2_HILBERT_PROJECTION_WITNESS`, explicitly consumes the existing
`WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN`.
`REGISTERED_PROJECTION_CLOSURE_NETWORK` propagates that witness through the
equivalent nodes. Exact finite capture does not establish that shifted
margin: at full budget it identifies the projection with the same unknown
weighted twin correlation.

Prior endpoint source snapshot: `4a5f574490b6b152e05d5fe4ef937970b5fd3abd`.

- [Classical arc plumbing and the separate signed growth admission](https://github.com/randogelist/attack-on-stokes/blob/4a5f574490b6b152e05d5fe4ef937970b5fd3abd/attack-on-tpc/AttackOnTPC/SignedMinorArcAdmitted.lean).
- [Weil analytic inputs and the inherited cofinal shifted-margin admission](https://github.com/randogelist/attack-on-stokes/blob/4a5f574490b6b152e05d5fe4ef937970b5fd3abd/attack-on-tpc/AttackOnTPC/WeilShiftedAdmitted.lean).
- [Exact PLSI master closure package](https://github.com/randogelist/attack-on-stokes/blob/4a5f574490b6b152e05d5fe4ef937970b5fd3abd/langlands-assembly/LanglandsAssembly/SoftATierExactPLSIMasterClosure.lean).

The displayed closure predicates specify targets; their definitions do not
assert those targets. Source preparation and static review do not promote
the admitted witnesses or the new declarations to verified proof evidence.

## 8. Assigned native work target

The explicit target is `+AttackOnTPC.ConjecturalProjectionAdmitted:leanArts`
on the already assigned `leaner-e-12` worker. It imports the five new modules
and contains dependency-report commands for the core equivalences, actual
Hilbert construction, rational casts, and registered witness. The root
`AttackOnTPC.lean` import is unchanged; the explicit target preserves the
acyclic import graph. Native results remain unobserved in this source note.
