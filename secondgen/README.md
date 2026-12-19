# secondgen

**Project:** APERY_AHVR_GRAM_PFA  
**Repository:** `randogelist/attack-on-stokes`  
**Branch:** `main`  
**Status:** Research scaffold; mathematical bridges remain open.

## Identity and scope

`secondgen` is the dedicated research workspace for the proposed unified
arithmetic–functional–spectral program. Its central objective is to develop
APERY_AHVR_GRAM_PFA and its common P-functional architecture.

This is a supporting research project. It does not change the repository-wide
MMSM project goal, replace existing packages, or promote any conjecture or
endpoint to theorem status.

## Major checkpoints

1. **P_ADMISSION** — bring the relevant arithmetic and theoretical structures
   into one common P-functional interface.
2. **P_COHERENCE** — prove compatibility of the arithmetic, functional,
   algebraic, and spectral representations on their specified common domains.
3. **UNIVERSAL_P_REALIZATION** — construct faithful forward realization and
   the required reconstruction maps.
4. **GLOBAL_P_CLOSURE** — establish coverage, separation, and exact recovery of
   the specified arithmetic relation structure.
5. **UNIVERSAL_ARITHMETIC_SPECTRAL_THEOREM** — extract downstream results only
   after the preceding obligations have been proved.

P_ADMISSION is the principal convergence node and is frozen as a strategic identity. It is not itself a proof of
faithfulness, completeness, or any downstream independence conjecture.

Its cross-package attachment to the FDSP₂/GP/HVR/Royal Court program is recorded in
[Irrationality-operator/FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER/P_ADMISSION_STRATEGIC_ANCHOR.md](../Irrationality-operator/FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER/P_ADMISSION_STRATEGIC_ANCHOR.md).
That record preserves P_ADMISSION as an external anchor, not an S08 prerequisite,
and keeps the canonical undeformed GP measure distinct from the code-dependent
S02 derived measures until an explicit common-moment map is proved.

## PNT-DAI receiver attachment

The relation-sensitive PNT-DAI receiver is attached to P_ADMISSION through [DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md](../DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md). Both use the same canonical odd-zeta derivative coordinates and evaluated polynomial gradient. The PNT-DAI moment combination is the P-functional evaluated on the Mangoldt moment tangent. Its canonical measure μ_Λ is distinct from the ordinary GP measure and the code-dependent S02 measures. The historical generic conditional receiver has a native pass under explicit assumptions; the newer Joint* direct receiver remains unverified. CX_PNT_DAI is the relation-sensitive annihilation condition, not classical RH/PNT, and is source-claimed equivalent to OZDI for canonical moment data. Deriving it from upstream RH/PNT/spectral assumptions remains the main analytical frontier.

## Foundational research engines

- **Apéry arithmetic:** recurrence data and the classical Apéry limit for
  `zeta(3)`, used as an arithmetic normalization anchor.
- **FDSP_1:** prime-local resolvent and moment structures.
- **FDSP_2:** deformed Dirichlet families and their analytic jets.
- **FDSP2_HYPERTRANSCENDENCE:** functional differential algebraic
  independence; keep this distinct from numerical algebraic independence of
  special values.
- **KING / Royal Court:** algebraic rank and admissible specialization
  mechanisms, with each transfer theorem stated explicitly.
- **GP/HVR Gram:** arithmetic moment measures, Gram kernels, and their
  completions.
- **QQRH:** proposed faithful spectral-closure input; assumptions and exact
  scope must remain visible.
- **AHVRPNT:** prime-power and spectral reconstruction interfaces.

## Proposed dependency spine

```text
Foundational engines
  ├── Apéry arithmetic ──> GP moment space ─────────┐
  ├── FDSP_1 ────────────> prime-local resolvents ──┤
  ├── FDSP_2 ────────────> boundary-jet bridge ─────┤
  │     └── FDSP2 hypertranscendence               │
  ├── KING / Royal Court ─> rank-transfer bridge ───┤
  └── QQRH / AHVRPNT ─────> spectral interfaces ────┤
                                                    v
                                               P_ADMISSION
                                                    |
                                               P_COHERENCE
                                                    |
                                         UNIVERSAL_P_REALIZATION
                                                    |
                                            GLOBAL_P_CLOSURE
                                                    |
                              UNIVERSAL_ARITHMETIC_SPECTRAL_THEOREM
```

This is a proposed dependency architecture. Arrows represent proof obligations,
not established implications.

## Initial work packages

1. `FDSP2_BOUNDARY_REALIZATION` — derive the exact boundary-jet coefficient
   identity and separately establish any required specialization-transfer
   theorem.
2. `APERY_GP_MOMENT_FOUNDATION` — define the discrete positive moment measure
   and prove its moment identities, including the total-mass normalization
   `mu_GP(total) = zeta(3)`.
3. `APERY_AHVR_GRAM_INTERTWINING` — construct and prove the arithmetic-to-
   spectral Gram correspondence under the actual AHVRPNT hypotheses.
4. `KING_ROYAL_COURT_RANK_TRANSFER` — identify the precise rank and
   specialization statements needed by the P-functional.
5. `P_ADMISSION` — define the relation space, evaluation functional,
   differential P-functional, and graded polynomial representation.
6. `P_COHERENCE` — prove commutativity of the required diagrams and
   compatibility of evaluation, Gram pairing, deformation, and reconstruction.

## Mathematical conventions

For (k,m\geq 0), define
[
  Z_{k,m}=\zeta^{(m)}(2k+3),\qquad
  d\mu_{GP}(t,x)=
  \sum_{n\geq1}n^{-3}\,
  \delta_{(n^{-2},\log n)}(t,x).
]
Then
[
  \int t^kx^m\,d\mu_{GP}
  =(-1)^m\zeta^{(m)}(2k+3),
  \qquad
  \mu_{GP}(\Omega)=\zeta(3).
]

These identities provide an exact moment and Gram foundation. They do not by
themselves establish algebraic independence, FDSP specialization transfer,
AHVRPNT intertwining, or QQRH faithful closure.

Use a graded tensor construction when representing polynomial products of
coordinates; do not treat a linear feature space as if it automatically
represented products.

## Evidence discipline

Every endpoint must retain its actual status:

- **AX:** authenticated theorem or identity available as an established input.
- **CX:** explicitly admitted conjectural assumption.
- **WX:** unresolved mathematical derivation.
- **BX:** complete on-paper derivation awaiting Lean verification.

A proposed diagram, source scaffold, positive Gram form, isometric embedding,
or functional independence theorem does not automatically prove numerical
specialization independence. An isometry does not imply surjectivity or
transport of polynomial evaluation. Every such bridge must be proved with
its domains and hypotheses explicit.

Native verification requires a separately authorized exact target and
assigned E-backed worker under the repository's operational contract.

## PreLean workspace

The current static preparation is in [PreLean/README.md](PreLean/README.md).
The separate Lean 4.33.0 package is configured by [lakefile.toml](lakefile.toml)
with opt-in library target `SecondgenPreLean`.

Initial source:
- `PreLean/Spine/Arithmetic/GPFiniteGram.lean`
- `PreLean/Spine/Arithmetic/AperyAnchor.lean`
- `PreLean/Spine/Admission/PFunctional.lean`

The FDSP2 boundary coefficient derivation is documented in
`PreLean/FDSP2_BOUNDARY_JET_DERIVATION.md`.

## P-functional identities

Import [`PreLean.Spine.Admission.PLinks`](PreLean/Spine/Admission/PLinks.lean)
to use the following results in `Secondgen.Admission`. The library is opt-in.
Each original foundation still has its own independent build target.

The native work check for [source `e504240f17`](https://github.com/randogelist/attack-on-stokes/commit/e504240f176e8152b73a0d31041fca3d7a8a5ae2)
passed on `leaner-e-01` on 2026-12-18 at 23:04 UTC.
[Request `secondgen-plinks-e504240f17-e01`](https://github.com/randogelist/test/blob/d3e63013ad77fdfca80891f8a8c6f40f809ee61a/requests/secondgen-plinks-e504240f17-e01.json)
built `secondgen` target `+PreLean.Spine.Admission.PLinks:leanArts`
with [exit code 0 on attempt 1](https://github.com/randogelist/test/actions/runs/50406939855/job/155523561656).
The receipt covers this target at that revision.

For a finite set $I$ of pairs $(k,m)$, let $Z_{k,m}=\zeta^{(m)}(2k+3)$,
$g_i=(\partial_i p)(Z)$, and $h^{(r)}_{k,m}=Z_{k+r,m}$.
For nonnegative integer shifts, `shifted_vanishing_iff` gives

$$
\left(\forall r\ge 0,\ \mathfrak P_p(h^{(r)})=0\right)
\quad\Longleftrightarrow\quad
\left(\forall i\in I,\ g_i=0\right).
$$

In particular, `exists_shift_with_nonzero_deriv` supplies a shifted line
with nonzero first derivative whenever the supported gradient is nonzero.

The proof expands each response as a moment. At the positive integer
$N=n+1$, the point is $x_n=N^{-2}$ and the coefficient is
$\beta_n=\sum_{(k,m)\in I} g_{k,m}(-\log N)^m/N^{2k+3}$.
Absolute summability makes $f\mapsto\sum_n\beta_n f(x_n)$ continuous on
$C([0,1],\mathbb C)$. Polynomial density determines this functional from
its moments. A continuous test isolates each atom, then feature separation
recovers the gradient, one real component at a time.

| Foundation | Application in Lean |
|---|---|
| A1 | [`radial_homogeneous`](PreLean/Spine/Admission/PLinks.lean) evaluates the Euler identity in a finite coordinate chart. |
| A2 | [`iteratedDeriv_PFunctional_bell`](PreLean/Spine/Admission/PBell.lean) evaluates jets for smooth local exponential charts with the gradient held fixed. |
| A3 | [`exists_gp_riesz`](PreLean/Spine/Admission/PGram.lean) constructs a single complex coefficient vector that works for all tangents. `pAdmissionNode_of_relation` supplies the Gram witnesses from a finite relation and a tangent. |
| A4 | [`shifted_moment`](PreLean/Spine/Admission/PArithmetic.lean) identifies the shifted response with $\sum_n\beta_n x_n^r$. |
| A5 | [`gp_separation` and `exists_gp_cutoff`](PreLean/Spine/Admission/PRank.lean) give feature independence and a finite positive-definite cutoff depending only on $I$. |
| A6 | [`pTransform_series`](PreLean/Spine/Admission/PLinks.lean) generates the shifted responses on the open unit disk. |
| A7 | [`gp_moment_unique`](PreLean/Spine/Admission/PMoments.lean) recovers the GP atomic weights from the moments. |
| A8 | [`pTransform_heat`](PreLean/Spine/Admission/PLinks.lean) realizes the same transform as a heat integral. |
| A9 | [`resolvent_jet_hasSum`](PreLean/Spine/Admission/PResolvent.lean) sums individually evaluated scalar resolvent jets at zero. |
| A10 | [`pFunctional_re_variation` and `pFunctional_im_variation`](PreLean/Spine/Admission/PVariation.lean) express the two real components as finite matrix determinant derivatives. |

[`pFunctional_hasDerivAt`](PreLean/Spine/Admission/PDerivative.lean)
identifies the response with the derivative of $p(Z+t h)$ at zero for
polynomials supported on $I$. The Gram pairing is complex bilinear.
The cutoff is existential and need not be minimal. The spectral statements
here concern scalar resolvents and finite matrices.

The condition $p(Z)=0$ alone gives no proof that all shifted responses
vanish. A proof of persistence along the chosen directions would be a
separate arithmetic result. Numerical algebraic independence remains open.

## AHVRPNT and the P-functional

The opt-in module [`PreLean.Spine.Admission.PAHVRPNT`](PreLean/Spine/Admission/PAHVRPNT.lean)
uses the pinned [AHVRPNT prime-power moments](../LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeMoments.lean)
for the character of conductor one. The original shifted zeta tangent and the
new prime-power moment tangent have different weights.

[Source `acbe0a9a91`](https://github.com/randogelist/attack-on-stokes/commit/acbe0a9a91a131acd38704397146eecb0cb5dec4)
passed the native work check on `leaner-e-01` on 2026-12-19 at 02:04 UTC.
[Request `secondgen-pahvrpnt-acbe0a9a91-e01`](https://github.com/randogelist/test/blob/2ccb47cef9326dbc1a989e427554f83e722c1942/requests/secondgen-pahvrpnt-acbe0a9a91-e01.json)
built `secondgen` target `+PreLean.Spine.Admission.PAHVRPNT:leanArts`
with [exit code 0 on attempt 1](https://github.com/randogelist/test/actions/runs/50428994927/job/155597545919).
The receipt covers this target at that revision.

Write $g_{k,m}=(\partial_{k,m}p)(Z)$ and keep the GP indexing $N=n+1$ from
the previous section. The tangent at $s$ in coordinate $(k,m)$ is
$(-1)^m\,\mathrm{primePowerMoment}(1,m,s+2k+3)$.
For $\operatorname{Re}(s)>-2$, [`ahvr_hasSum`](PreLean/Spine/Admission/PAHVRSeries.lean)
identifies its response with the convergent series

$$
M_p(s)=\mathfrak P_p(\mathrm{ahvrTangent}(s))
=\sum_{n\ge0}\frac{\Lambda(n+1)\,\beta_n}{(n+1)^s}.
$$

The shift puts every provider argument in the half-plane of absolute
convergence. [`ahvr_euler_pairing`](PreLean/Spine/Admission/PAHVRGerm.lean)
identifies the same response with the P-pairing of the correction jets
minus that of the Euler-germ jets. The correction includes the principal pole.

### Subexponential growth target

[`AHVRSubexponentialCriterion`](PreLean/Spine/Admission/PAHVRPNT.lean)
asks for an upper bound on the **full** corrected response for each
polynomial relation $p(Z)=0$. Take the variables occurring in $p$ and
include every lower logarithmic order at each first coordinate. Write
$d$ for the resulting count and put

$$
H_p(r)=(2^d+1)^{2r}|M_p(2r)|.
$$

The [growth condition](PreLean/Spine/Admission/PAHVRGrowth.lean) is

$$
\boxed{\displaystyle
\lim_{r\to\infty}\frac{\log(1+H_p(r))}{r}=0.}
$$

Equivalently, for each $\varepsilon>0$, $H_p(r)\le e^{\varepsilon r}$
for all sufficiently large $r$. The starting index may depend on $p$
and $\varepsilon$. The added one makes the logarithm defined at zero.

**Why normalize?** A nonzero gradient already gives decaying raw moments.
The first surviving prime power $a$ satisfies $a\le 2^d$. After
normalization, [`ahvr_positive_log_rate`](PreLean/Spine/Admission/PAHVRSubexponential.lean)
gives the strictly positive limiting rate
$2\log((2^d+1)/a)$. A zero gradient gives $H_p(r)=0$ for every $r$.
This dichotomy also makes the weaker requirement of arbitrarily late
samples at each positive rate equivalent for this family.

**One sequence for all polynomials.** To avoid testing whether a polynomial
is a relation, enumerate all nonzero rational polynomials $P_1,P_2,\ldots$
and take approximants $X_N$ with $2^N|X_{i,N}-Z_i|\to0$ for each fixed $i$.
The [capped maximum](PreLean/Spine/Admission/PAHVREnvelope.lean) is

$$
G_N=\max\left(1,\max_{1\le j\le N}
\frac{1}{\max(2^{-\lfloor N/j\rfloor},\,|P_j(X_N)|)}\right).
$$

The same open target is $G_N=e^{o(N)}$, or $\log(G_N)/N\to 0$. A fixed relation eventually
reaches its exponential cap. In the absence of relations, the first
finitely many entries are eventually bounded and the remaining caps
have arbitrarily small rates. Lean uses zero-based indices and allows
any surjective enumeration. The [finite Dirichlet sums](PreLean/Spine/Admission/PAHVRFiniteInput.lean)
give one instance with error below $4^{-N}$. The cutoff and default
enumeration use noncomputable choices. The [DAI note](../DAI/PAHVRPNT_Subexponential_Growth.md)
describes a separate Euler approximation.

[`algebraicIndependent_iff_ahvr_subexponential` and `ahvr_subexponential_iff_scalar_growth`](PreLean/Spine/Admission/PAHVRPNT.lean)
prove that these targets are equivalent to joint algebraic independence
of the jets over $\mathbb Q$. The required growth bound remains open.

### Binomial growth and the finite inequality

For a fixed rational polynomial $p$ write $b_m=\Lambda(m)\beta_{m-1}$.
The [binomial transform](PreLean/Spine/Admission/PAHVRBinomial.lean) is

$$
B_p(N)=\sum_{r=0}^N\binom Nr M_p(2r)
      =\sum_{m\ge2} b_m(1+m^{-2})^N.
$$

If the evaluated gradient vanishes, every term is zero. Otherwise the
first $q$ with $b_q\ne0$ is a prime power, and
$B_p(N)/(1+q^{-2})^N\to b_q$. The limit of
$\log(1+|B_p(N)|)/N$ is then $\log(1+q^{-2})>0$.
This gives a common growth criterion for all supports.

For a finite test take $X_N$ from the [first $4^N$ Dirichlet terms](PreLean/Spine/Admission/PAHVRExplicitInput.lean)
of each required jet. Write $\widehat B_p(N)$ for the sum over $2\le m\le N$
with the gradient evaluated at $X_N$. The [absolute error](PreLean/Spine/Admission/PAHVRBinomialFinite.lean)
tends to zero. The proof works for any $X_N$ with $2^N|X_{i,N}-Z_i|\to0$
at each fixed coordinate. It bounds the omitted weights by $e$ and uses
the vanishing weight at $m=1$ to control the gradient error.

The [finite inequality](PreLean/Spine/Admission/PAHVRBinomialTest.lean) asks
that **for each fixed rational polynomial** the following hold at arbitrarily
large $N$.

$$
\boxed{|\widehat B_p(N)|\le 1+2^N|p(X_N)|.}
$$

When $p(Z)\ne0$, the right hand side dominates on the $2^N$ scale.
A relation with zero gradient also passes eventually. For a relation
with nonzero gradient the left hand side grows exponentially and the
right hand side tends to one, so the test eventually fails. If any
nonzero relation exists, a least-degree one has nonzero gradient.

[The two equivalences](PreLean/Spine/Admission/PAHVRPNT.lean) identify
joint algebraic independence with subexponential growth of $|B_p|$ for
every relation, and with the finite inequality for every polynomial.
The universal estimate is open. The sums use exact real logarithms,
and one successful stage does not prove the estimate.

### Cofinal finite inequalities under Ball–Rivoal

[CX_BR](PreLean/Spine/Admission/PAHVRBRRank.lean) is the external input
that the rational span of $1,\zeta(3),\zeta(5),\ldots$ is infinite-dimensional.
Lean derives this from unbounded ranks of the finite prefixes and proves
it equivalent to escaping every finite-dimensional rational subspace
beyond every starting index. The rank lower bound itself remains external
([Rivoal, Theorem 1](https://arxiv.org/pdf/math/0008051)).

Fix a finite set $I$ of jet coordinates, a degree bound $d$ and an index
$K$. Under this hypothesis [the cofinal theorem](PreLean/Spine/Admission/PAHVRPNT.lean)
gives a single $k\ge K$ larger than every first coordinate in $I$, with
$\zeta(2k+3)$ irrational. For every $a\in\mathbb Q$ with $a\ne0$ and every
rational polynomial $Q$ supported on $I$ with total degree at most $d$, put

$$
p=aX_{k,0}+Q.
$$

Then $p(Z)\ne0$, and $|\widehat B_p(N)|\le 1+2^N|p(X_N)|$ for all
sufficiently large $N$. The choice of $k$ precedes $a,Q$, while the
starting stage may depend on them.

The [bounded-degree evaluations](PreLean/Spine/Admission/PAHVRBRSpan.lean)
fit in a finite-dimensional rational space containing 1. Choosing an odd
value outside that space [rules out cancellation](PreLean/Spine/Admission/PAHVRBR.lean).
The old coordinates can include derivatives. The new value occurs only
linearly, so the argument leaves transcendence and full OZDI open.

### Cofinal multiplication of relations

Use the same $I,d$ and write $A=aX_{k,0}+Q$. Under CX_BR there are
[arbitrarily late choices of $k$](PreLean/Spine/Admission/PAHVRBRTransition.lean)
for which $A(Z)\ne0$ simultaneously for all the allowed $a,Q$.
Multiplication by $A$ preserves and reflects $p(Z)=0$. For each fixed
$A,p$, the two finite tests agree for all sufficiently large $N$.

For a relation $p$ the product rule on
[each polynomial's own variables](PreLean/Spine/Admission/PAHVRProductSupport.lean)
gives the exact identity $\mathfrak P_{Ap}(h)=A(Z)\mathfrak P_p(h)$ for
every direction $h$. In particular,

$$
\begin{aligned}
\mathcal P_{Ap}(z)&=A(Z)\mathcal P_p(z), & b_m(Ap)&=A(Z)b_m(p),\\
M_{Ap}(s)&=A(Z)M_p(s), & B_{Ap}(N)&=A(Z)B_p(N).
\end{aligned}
$$

Here $\mathcal P$ denotes the all-integer transform on $|z|<1$.
A nonzero factor preserves the first surviving prime power and the
subexponential growth condition. The [finite response](PreLean/Spine/Admission/PAHVRBRPreservation.lean)
retains both terms of the product rule even when $p(Z)=0$.

$$
\widehat B_{Ap}(N)=A(X_N)\widehat B_p(N)+p(X_N)\widehat B_A(N).
$$

For a fixed multiplier and a relation,
$\widehat B_{Ap}(N)-A(Z)\widehat B_p(N)\to0$. If $\nabla p(Z)\ne0$,
the quotient $\widehat B_{Ap}(N)/\widehat B_p(N)$ tends to $A(Z)$.

With $A=X_{k,0}$ the [second Dirichlet term](PreLean/Spine/Admission/PAHVRBRLimit.lean)
gives $4^k(\zeta(2k+3)-1)\to1/8$. Thus for a relation and fixed $N$,

$$
4^k\bigl(B_{X_{k,0}p}(N)-B_p(N)\bigr)\longrightarrow B_p(N)/8.
$$

The same limit holds for the transform at fixed $|z|<1$. Under CX_BR,
if $B_p(N)\ne0$, the new responses can lie arbitrarily close to it
while escaping any prescribed finite-dimensional rational subspace.
The index $k$ can exceed any fixed lower bound.

Let $V_N$ be the [rational span](PreLean/Spine/Admission/PAHVRBRResponseRank.lean)
of $B_p(N)$ over all relations. Under CX_BR, a single nonzero response
forces $V_N$ to be infinite-dimensional. A least-degree nonzero relation
would give a nonzero response at every sufficiently large stage. Hence
[the universal finite inequality](PreLean/Spine/Admission/PAHVRPNT.lean)
is equivalent under CX_BR to finite dimension of $V_N$ at arbitrarily
late stages **common to all relations**. The resulting target is

$$
\forall L\in\mathbb N,\quad\exists N\ge L,\quad \dim_{\mathbb Q}V_N<\infty.
$$

The dimension can depend on $N$. Establishing this condition remains open.

### Recovering a polynomial value from finite binomial responses

For $k\ge N$ let $A_k=8\cdot4^k(X_{k,0}-1)-1$. Use the same input $X_N$
and arithmetic cutoff $N$ in the following [finite responses](PreLean/Spine/Admission/PAHVRBRCentered.lean).

$$
D_{p,k}(N)=\widehat B_{A_kp}(N)
=8\cdot4^k\left(\widehat B_{X_{k,0}p}(N)-\widehat B_p(N)\right)-\widehat B_p(N).
$$

For **every fixed rational polynomial** the
[recovery identity](PreLean/Spine/Admission/PAHVRBRDiagonal.lean) is

$$
\boxed{D_{p,k}(N)=(\log 2)\,p(Z)\,(5/4)^N+o(1).}
$$

[`brRead_diagonal_uniform`](PreLean/Spine/Admission/PAHVRBRDiagonalTest.lean)
proves that the absolute error tends to zero uniformly over all $k\ge N$. The proof
uses the two terms in the finite product rule. In the first term the
[centered jet](PreLean/Spine/Admission/PAHVRBRDiagonalJet.lean) cancels
the Dirichlet contributions at 1 and 2, so $2^N A_k(X_N)\to0$.
In the second term [the partial in the new coordinate](PreLean/Spine/Admission/PAHVRBRDiagonalRow.lean)
keeps the contribution at 2, with $\Lambda(2)=\log 2$ and $1+2^{-2}=5/4$.
For integers $m\ge3$, $2^N(4/m^2)^k\le(8/9)^N$ bounds the remaining
powers in both estimates.

For a relation, even one with zero gradient, $D_{p,k}(N)\to0$.
Otherwise its norm grows at rate $(5/4)^N$. The
[threshold theorem](PreLean/Spine/Admission/PAHVRBRDiagonalTest.lean)
expresses joint algebraic independence as a condition on two finite responses.

$$
\forall p\ne0,\quad\forall L,\quad\exists N\ge L,\quad |D_{p,N}(N)|>1.
$$

One can also choose any $k\ge N$ separately at each successful stage.
These statements use no Ball–Rivoal hypothesis. The stage threshold
depends on $p$. One observation above 1 cannot certify a nonrelation.
The formula uses exact sums. Subtracting nearly equal floating-point
responses before multiplying by $4^k$ can amplify numerical errors.

**What CX_BR adds.** Given any sequence of finite-dimensional rational
spaces $W_N\subset\mathbb C$, [`CX_BR.centered_recovery`](PreLean/Spine/Admission/PAHVRBRDiagonalTest.lean)
gives one strictly increasing sequence $k(N)$ for every polynomial.
The multiplier values $A_{k(N)}(Z)$ tend to zero and
avoid $W_N$ at every stage. In particular they are nonzero and the
transition preserves and reflects the relation property.

There is also a [local rank criterion](PreLean/Spine/Admission/PAHVRBRLocalRank.lean).
For a relation $p$, keep only the exact responses $B_{X_{k,0}p}(N)$ with
$k\ge K_N$ and $|B_{X_{k,0}p}(N)-B_p(N)|<\varepsilon_N$. Under CX_BR
their rational span is finite-dimensional exactly when $B_p(N)=0$.
The [centered threshold](PreLean/Spine/Admission/PAHVRPNT.lean) is thus
equivalent to finite local dimension at arbitrarily late stages for
each relation separately. The stages can depend on $p$, the starting
indices $K_N$ are arbitrary and the positive radii can shrink as fast
as desired.

### Rational dependence along a single sequence of AHVRPNT responses

Write $a_k=A_k(Z)$ and choose a strictly increasing sequence $k(N)$.
Its [exact trace](PreLean/Spine/Admission/PAHVRBRExact.lean) is
$T_p(N)=B_{A_{k(N)}p}(N)$. For every fixed $p$ the full prime-power
sum and the finite sum satisfy

$$
T_p(N)-D_{p,k(N)}(N)\longrightarrow0,\qquad
T_p(N)=(\log 2)\,p(Z)(5/4)^N+o(1).
$$

Thus $T_p(N)\to0$ exactly when $p(Z)=0$. These limits hold without CX_BR.
For a relation, $T_p(N)=a_{k(N)} B_p(N)$ holds exactly. The
[third Dirichlet term](PreLean/Spine/Admission/PAHVRBRThirdTerm.lean)
gives $a_k/(4/9)^k\to8/27$. If $\nabla p(Z)\ne0$ and $q$ is the
first surviving prime power, this yields

$$
\frac{T_p(N)}{(4/9)^{k(N)}(1+q^{-2})^N}
\longrightarrow \frac{8}{27}b_q(p)\ne0.
$$

For every strictly increasing $k(N)$ the [geometric bound](PreLean/Spine/Admission/PAHVRBRSummable.lean)
$|T_p(N)|\le (8/9)^N$ holds eventually on each relation. Consequently

$$
\sum_{N\ge0}|T_p(N)|<\infty\quad\Longleftrightarrow\quad p(Z)=0.
$$

**One choice for all polynomials.** Under CX_BR, prescribe any positive
tolerances $\delta_N$ and finite-dimensional rational spaces $W_N$.
[The selection theorem](PreLean/Spine/Admission/PAHVRBRTraceSchedule.lean)
gives one strictly increasing $k(N)$ with the following properties.

* The multipliers $a_{k(N)}$ are linearly independent over $\mathbb Q$,
  and $a_{k(N)}\notin W_N$ at each stage.
* Each relation eventually satisfies $|T_p(N)|<\delta_N$. The starting
  stage may depend on $p$.
* For every relation with nonzero gradient, each sufficiently late
  $T_p(N)$ lies outside the rational span of **all** earlier $T_p(i)$.
  In particular the sequence has a linearly independent tail.

The [converse](PreLean/Spine/Admission/PAHVRBRSummable.lean) also holds.
Existence of a sequence satisfying the conditions of `BRTraceSchedule`
is equivalent to CX_BR, since all the independent $a_{k(N)}$ belong to
the rational span of 1 and the odd zeta values.

The construction enumerates nonzero polynomials. For each of the first
$N$ polynomials with $B_p(N)\ne0$, include the ratios
$a_{k(i)}B_p(i)/B_p(N)$ for $i<N$ in a
[finite-dimensional rational span](PreLean/Spine/Admission/PAHVRBRHistory.lean).
Include the earlier multipliers and $W_N$ as well. The
[recursive choice](PreLean/Spine/Admission/PAHVRBRSelection.lean)
escapes this span with $|a_{k(N)}|<\delta_N/2^N$. For fixed $p$,
$B_p(N)/2^N\to0$, which gives the required tolerance.

**Equivalent open target.** For such a choice, joint algebraic independence
is equivalent to the [following assertion](PreLean/Spine/Admission/PAHVRBRReturn.lean)
for every rational polynomial $p$.

$$
T_p(N)\to0\quad\Longrightarrow\quad
T_p(N)\in\operatorname{span}_{\mathbb Q}\{T_p(i):i<N\}
\quad\text{for arbitrarily large }N.
$$

If $\delta_N\to0$, the premise may instead be $|T_p(N)|<\delta_N$
eventually. A least-degree nonzero relation would violate the conclusion.
The equivalent [summability criterion](PreLean/Spine/Admission/PAHVRBRSummable.lean)
asks whether this family contains **any absolutely summable trace with a
rationally independent tail**. Excluding such a trace would prove OZDI.
The construction is existential and uses exact responses. A vanishing
absolute error for the finite sums does not transfer rational dependence.

### Recovering individual prime powers from two finite readings

Fix $p$ and choose indices $N\le k(N)<\ell(N)$ eventually. At each stage
use the **same cutoff** for both readings. With $r=4/9$, form the
[divided difference](PreLean/Spine/Admission/PAHVRBRDifference.lean)

$$
S_p(N)=\frac{D_{p,k(N)}(N)-D_{p,\ell(N)}(N)}
{r^{k(N)}-r^{\ell(N)}}.
$$

The common term $(\log 2)\,p(X_N)(5/4)^N$ cancels exactly. The term
at 2 inside $B_p(N)$ can still survive. The [centered value](PreLean/Spine/Admission/PAHVRBRDifferenceJet.lean)
and the [partial derivative](PreLean/Spine/Admission/PAHVRBRDifferenceRow.lean)
each contribute at 3. With $c=8/27$ this gives

$$
S_p(N)=c\left(B_p(N)+(\log 3)\,p(Z)(10/9)^N\right)+o(1).
$$

For a relation the extra term vanishes. For general $p$ the same finite
readings give a correction that uses no prior knowledge of $p(Z)$.

$$
U_p(N)=S_p(N)-c\frac{\log 3}{\log 2}(8/9)^N D_{p,k(N)}(N)
      =cB_p(N)+o(1).
$$

Write $a_j=1+j^{-2}$ and set $b_1=0$. For every fixed $J\ge1$ the
[coefficient limit](PreLean/Spine/Admission/PAHVRBRAsymptotics.lean) is

$$
\frac{U_p(N)-c\sum_{1\le j<J} b_j(p)a_j^N}{a_J^N}
\longrightarrow c\,b_J(p).
$$

This includes vanishing coefficients. Lean uses index $M=J-1$ and the
[prefix](PreLean/Spine/Admission/PAHVRBRExpansion.lean) uses the exact
gradient. If $\nabla p(Z)\ne0$, let $q$ be the first prime power with
$b_q(p)\ne0$. Then $U_p$ is eventually nonzero and the
[ratio and rate](PreLean/Spine/Admission/PAHVRBRRatio.lean) satisfy

$$
\frac{U_p(N+1)}{U_p(N)}\to a_q,\qquad
\left(\left|\frac{U_p(N+1)}{U_p(N)}\right|-1\right)^{-1/2}\to q,\qquad
\frac{\log(1+|U_p(N)|)}{N}\to\log a_q>0.
$$

For a relation these limits also hold for $S_p$ under the same gradient
hypothesis. The estimates require no CX_BR input. On a Ball–Rivoal
schedule one may take $\ell(N)=k(N+1)$.

[Two examples](PreLean/Spine/Admission/PAHVRBRExamples.lean) separate the
contributions. For $p=1$ the raw difference is $c(\log 3)(10/9)^N+o(1)$.
For $p=X_{0,0}$, which evaluates to $\zeta(3)\ne0$, the corrected reading
has two explicit terms.

$$
U_p(N)=\frac{\log 2}{27}(5/4)^N+\frac{8\log 3}{729}(10/9)^N
       +o\big((10/9)^N\big).
$$

The consecutive ratio tends to $5/4$. After subtracting the first term,
the ratio tends to $10/9$ and the recovered integer is 3. These estimates
leave open whether any relation has a nonzero evaluated gradient.

### Recovering coefficients and the P-functional from consecutive readings

The exact prefix above can be eliminated. Let $Eu(N)=u(N+1)$, and
keep $a_j=1+j^{-2}$ and $c=8/27$. The [order $d$ operator](PreLean/Spine/Admission/PAHVRBRShift.lean)
and its factor on a geometric term are

$$
L_d=\prod_{j=2}^{d+1}(E-a_j),\qquad
F_d(q)=\prod_{j=2}^{d+1}(a_q-a_j).
$$

For a fixed integer $q\ge2$ the [estimate](PreLean/Spine/Admission/PAHVRBRExtraction.lean)

$$
\widehat b_q(N)=\frac{L_{q-2}U_p(N)}{cF_{q-2}(q)a_q^N}
$$

uses only $U_p(N),\ldots,U_p(N+q-2)$ and the known bases. It converges
to $b_q(p)$, with the following scaled error.

$$
\frac{\widehat b_q(N)-b_q(p)}{(a_{q+1}/a_q)^N}
\longrightarrow b_{q+1}(p)\,\frac{F_{q-2}(q+1)}{F_{q-2}(q)}.
$$

This also covers a zero next coefficient. For a relation, $S_p$ gives
the same coefficient limits directly.

**Recovering the gradient.** Fix a finite coordinate set $I$ containing
the variables of $p$. Let $D$ be the cardinality of its jet closure.
Choose any prime $r$ and starting exponent $b+1$. The [decoder](PreLean/Spine/Admission/PAHVRBRDecode.lean)
applies a fixed inverse matrix to the estimates for
$r^{b+1},\ldots,r^{b+D}$. For $D>0$ the window ends at $N+r^{b+D}-2$.
The resulting vector converges to the evaluated gradient on $I$.
Pairing it with a fixed tangent gives the P-functional in the limit.
The same vector recovers the AHVRPNT spectral response at each fixed
shift and the original atomic transform uniformly on every closed
disk $|z|\le\rho<1$. These are exact-arithmetic limits. The factors
in the denominator can be small, so numerical stability needs a
separate estimate.

### Fixed and growing numbers of shifts

For $\nabla p(Z)\ne0$, [only finitely many prime powers](PreLean/Spine/Admission/PAHVRBRSupport.lean)
can have zero coefficient. For each [fixed order](PreLean/Spine/Admission/PAHVRBRFixed.lean)
$d$, let $q$ be the least integer above $d+1$ with $b_q(p)\ne0$.
This $q$ is a prime power, and

$$
\frac{L_dU_p(N+1)}{L_dU_p(N)}\to a_q,\qquad
\frac{\log(1+|L_dU_p(N)|)}{N}\to\log a_q>0.
$$

For $p=X_{0,0}$, the order-two operator $(E-10/9)(E-5/4)$
uses three consecutive values of $U_p$. Its ratio tends to $17/16$,
exposing the prime square 4.

For **every fixed polynomial**, take any $d(N)\to\infty$ with
$d(N)/N\to0$, for instance [the integer square root](PreLean/Spine/Admission/PAHVRBRSublinear.lean).
Then [the simultaneous limit](PreLean/Spine/Admission/PAHVRBRGrowing.lean) is

$$
\boxed{\displaystyle
\frac{\log(1+|L_{d(N)}U_p(N)|)}{N}\longrightarrow0.}
$$

Indeed, for each fixed $M$, all orders $d\ge M$ remove the same
initial prefix. The [shift bound](PreLean/Spine/Admission/PAHVRBRShiftBound.lean)
gives $|L_dU_p(N)|\le C_{p,M,k,\ell}4^d a_{M+1}^N$ for all sufficiently large
$N$ on the chosen pair of index sequences. The logarithmic cost of
$4^{d(N)}$ tends to zero after division by $N$, and $a_{M+1}\to1$.

The same growing-order conclusion holds for the raw difference on
a relation. No CX_BR input is required. For $X_{0,0}$ the growing-order
rate is zero even though the original rate is $\log(5/4)$. Subexponential
growth for the unfiltered responses of all relations remains open.

### Quantitative decay of the shifted responses

Write $W_p=\sum_{q\ge2}|b_q(p)|$. For the exact response the
[all-orders estimate](PreLean/Spine/Admission/PAHVRBRExactBound.lean) is

$$
|L_d B_p(N)|\le
\frac{W_p}{((d+1)!)^2}\exp\left(\frac{N}{(d+2)^2}\right).
$$

Indeed $F_d(q)$ vanishes for $2\le q\le d+1$. Every surviving factor
satisfies $|a_q-a_j|\le j^{-2}$, giving the
[factorial denominator](PreLean/Spine/Admission/PAHVRBRFactorial.lean).
For $N\le(d+2)^3$, even the bound $|F_d(q)|\le4^{-d}$ gives
$|L_d B_p(N)|\le9W_p(3/4)^d$.

**An enlarged arithmetic cutoff.** At stage $N$ keep the same jet input
$X_N$ and exponent $N$. The [finite reading](PreLean/Spine/Admission/PAHVRBRFast.lean)
$B_p^{*}(N)$ uses the first $4^N$ integers in the arithmetic sum in
place of the first $N$. The [absolute Dirichlet series at $s=-1$](PreLean/Spine/Admission/PAHVRBRFastTail.lean)
controls the omitted tail. Polynomial evaluation at $X_N$ has error
$o(4^{-N})$, so the full comparison is $B_p^{*}(N)-B_p(N)=o(2^{-N})$.

For all sufficiently large $N$ and every $d$ with $4d\le N\le(d+2)^3$,
[the finite estimate](PreLean/Spine/Admission/PAHVRBRDecay.lean) is

$$
|L_d B_p^{*}(N)|\le(1+9W_p)(3/4)^d.
$$

Consequently, for every fixed polynomial $p$ and integer $k\ge0$,

$$
\sum_{N\ge0} N^k |L_{d(N)} B_p^{*}(N)|<\infty
\quad\text{if}\quad 4d(N)\le N\le(d(N)+2)^3\ \text{eventually}.
$$

The [integer square root](PreLean/Spine/Admission/PAHVRBRCubeSummable.lean)
is one explicit order. The exact series has the same summability under
the sole eventual condition $N\le(d(N)+2)^3$.

**The original cutoff.** For a relation $p(Z)=0$, one
[centered reading](PreLean/Spine/Admission/PAHVRBRSingle.lean) per stage suffices.

$$
V_p(N)=\frac{D_{p,N}(N)}{(4/9)^N}=\frac8{27}B_p(N)+o(1).
$$

The diagonal comparison adapts the asymptotic argument in the
[DAI Taylor bridge](../DAI/PAHVRPNT_TaylorBridge.lean). It gives the
coefficient and gradient limits for $V_p$ on a relation. The standalone
DAI file is outside the checked target.

[Shift amplification](PreLean/Spine/Admission/PAHVRBRNoise.lean) is at
most $2^{d+1}$ times a uniform bound on the input errors. Thus when
$N\le(d(N)+2)^3$ eventually, the [transfer theorem](PreLean/Spine/Admission/PAHVRBRTransfer.lean)
gives

$$
2^{-d(N)} L_{d(N)}U_p(N)\to0.
$$

This holds for every fixed $p$. For a relation it holds also for $S_p$
and $V_p$. The factor $2^{-d(N)}$ is part of this conclusion. The
absolute summability result above uses the exact response or the larger
cutoff. All these estimates leave the unfiltered growth criterion open.

### Detection by shifts

**Positive even shifts suffice.**
[`ahvr_even_vanishing_iff`](PreLean/Spine/Admission/PAHVRSeparation.lean) proves

$$
\left(\forall r\in\mathbb N,\ M_p(2r+2)=0\right)
\quad\Longleftrightarrow\quad
\left(\forall i\in I,\ g_i=0\right).
$$

These samples are the moments of $\Lambda(n+1)\beta_n x_n$ on the GP
support. A7 recovers the weights. Every $x_n$ is positive and the von
Mangoldt function is nonzero at every prime, so A5 on the infinite set
of primes recovers the gradient. This argument uses the specific finite
exponential-logarithmic form of the GP coefficients. An arbitrary sequence
cannot be recovered from its values on prime powers.

* `ahvr_iff_shifted_vanishing` equates vanishing on the half-plane
  $\operatorname{Re}(s)>1$ with vanishing on the original shifted zeta family.
* `exists_ahvr_nonzero_deriv` provides a positive even shift detecting any
  nonzero supported gradient by a directional derivative.
* `ahvr_zero_statistic_limit` transfers AHVRPNT's principal zero-counting
  limit through the finite P-functional for any coordinate family of
  compactly supported continuous real tests. This uses the provider's
  critical-line multiplicities.

### Recovering the original transform from the principal spectrum

For real $s\ge 0$, put $u_k=s+2k+3$. Let $C$ be the principal Euler
correction and $\gamma_j$ the ordinates indexed by AHVR with multiplicity.
The [real trace identity](PreLean/Spine/Admission/PAHVRTrace.lean) and
[termwise differentiation](PreLean/Spine/Admission/PAHVRKernel.lean) give
the following form of [`ahvr_spectral_eq_moment`](PreLean/Spine/Admission/PAHVRSpectral.lean).

$$
K_m(u,t)=\operatorname{Re}\frac{(-1)^m m!}{(u-\tfrac12+it)^{m+1}},
\qquad
M_p(s)=\sum_{(k,m)\in I} g_{k,m}
\left(C^{(m)}(u_k)-\sum_j K_m(u_k,\gamma_j)\right).
$$

The zero sums converge absolutely. The spectral argument uses
[AHVR's principal witness](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/AHVRBuild.lean#L46),
which invokes the pinned package's [`riemannHypothesis` declaration](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/AHVRPrincipal.lean#L13)
to locate the zeros on the critical line.

[`exists_ahvr_reconstruction`](PreLean/Spine/Admission/PAHVRFinite.lean)
gives a finite prefix $2,4,\ldots,2L$ depending only on $I$.
The common kernels of successive measurements stabilize on $\mathbb C^I$.
Separation makes the stabilized kernel zero, so the measurements span the
dual. Every direction has a linear reconstruction valid for all $p$.

In particular, let $F_i(z)$ denote the original atomic transform of the
coordinate polynomial $X_i$ on $\{i\}$. For $|z|<1$,
[`exists_pTransform_ahvr_reconstruction`](PreLean/Spine/Admission/PAHVRSpectral.lean)
gives one matrix $A$ depending only on $I$ such that

$$
P_p(z)=\sum_{n\ge 0}\frac{\beta_n}{1-zx_n}
=\sum_{r=1}^{L}\left(\sum_{i\in I} F_i(z) A_{ir}\right) M_p(2r).
$$

This recovers contributions from all positive integers, including those
outside the prime powers. The coordinate functions carry the dependence
on $z$. The proof gives existence of $L$ and $A$ without numerical values.

For the compact version, [`ahvrWindow`](PreLean/Spine/Admission/PAHVRWindow.lean)
multiplies each $K_m$ by $\min(1,\max(0,R+1-|t|))$.
`ahvr_window_response_limit` and the same matrix formula recover $P_p(z)$
as $R\to\infty$ from the corrected compact zero statistics.

### Exact recovery at a fixed window

**Sample count.** Fix a finite coordinate set $I$ and any $B\in\mathbb N$.
[`exists_ahvr_sample_equiv`](PreLean/Spine/Admission/PAHVRFinite.lean)
selects $|I|$ distinct shifts $2q_r$ with $q_r>B$. The proof inserts
$x_n^{B+1}$ in the atomic weights, so discarding an initial segment still
leaves a separating family. Selecting a basis from that family gives the
count. The [dimension lower bound](PreLean/Spine/Admission/PAHVRSampling.lean)
is sharp for complex-linear measurements on all of $\mathbb C^I$.
The selected shifts need not be consecutive.

**Window size.** Write $E$ for the full sampling matrix and $W_R$ for
the same matrix using compact tests, both with the Euler correction.
For $v=(g_i)_{i\in I}$ the entries of $W_Rv$ are the corrected compact
zero statistics. Each test has [finite support on the zeros](../LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeZeros.lean#L87).
The [kernel estimates](PreLean/Spine/Admission/PAHVRTail.lean) give a
common tail bound in the sup norm.

$$
T(R)=\sum_{|\gamma_j|>R}\frac{1}{1+\gamma_j^2}\longrightarrow 0,
\qquad \|(W_R-E)v\|_\infty\le S\,T(R)\,\|v\|_\infty .
$$

Here $S$ sums the entry bounds over the chosen shifts and coordinates.
At argument $u$, the entry bound is $u-1/2$ for order zero and $m!$ for
order $m>0$. If $\|E^{-1}\|\le K$ and $K S T(R)\le 1/2$, the
[perturbation estimate](PreLean/Spine/Admission/PAHVRInverse.lean) gives
an inverse $D_R=W_R^{-1}$ with $\|D_R\|\le 2K$.

**Reconstruction and stability.**
[`exists_pTransform_finite_window`](PreLean/Spine/Admission/PAHVRPNT.lean)
uses this inverse for every sufficiently large fixed $R$. Given samples
$y$, put $\widehat P_R(z;y)=\sum_{i\in I}(D_R y)_i F_i(z)$.
For every $0\le\rho<1$ there is a constant $C_\rho$ such that

$$
\widehat P_R(z;W_Rv)=P_p(z),\qquad
|\widehat P_R(z;y)-P_p(z)|\le C_\rho\|y-W_Rv\|_\infty
\quad (|z|\le\rho).
$$

The bound is uniform in $p$, $z$ on this disk and all sufficiently large
$R$. Exact recovery uses the inverse calibrated for the chosen window.
Individual windowed samples can still differ from the full moments.

**Prime-power limit.**
[`exists_pTransform_prime_limit`](PreLean/Spine/Admission/PAHVRPNT.lean)
replaces each compact zero statistic by AHVRPNT's weighted
`primeMomentResponse` statistic. At fixed sufficiently large $R$, the
reconstructed functions converge uniformly to $P_p$ on each closed
subdisk as the provider's width index $X$ tends to infinity.
The prime moments themselves use infinite series.

The proofs give no numerical shifts, radius threshold or condition number.

### Finite prime sums and compact zero statistics

For the selected shifts $2q_r$ define the [truncated moments](PreLean/Spine/Admission/PAHVRCutoff.lean)

$$
y_N(p)_r=\sum_{n=0}^{N-1}\Lambda(n+1)\beta_n x_n^{q_r}.
$$

Only prime powers up to $N$ contribute. These are direct truncations of
the arithmetic moments. The index $N$ is independent of AHVRPNT's width
index $X$ above.

[`exists_ahvr_finite_transfer`](PreLean/Spine/Admission/PAHVRPNT.lean)
gives thresholds $N_0,R_0$ depending on the selected measurements.
For all $N\ge N_0$ and $R\ge R_0$, linear isomorphisms $D_N$ and $T_{N,R}$
work simultaneously for every polynomial on $I$.

$$
D_N y_N(p)=v,\qquad
T_{N,R}y_N(p)=W_Rv,\qquad
P_p(z)=\sum_{i\in I}(D_N y_N(p))_i F_i(z)\quad (|z|<1).
$$

The inverse norms $\|D_N\|$ are uniformly bounded. This is a finite
change of coordinates through the gradient $v$. Both sample families
depend on $v$, and the functions $F_i$ still contain infinite series.
The proof gives neither a numerical cutoff nor an operator intertwiner
on the full AHVR space.

### Late shifts and polynomial relations

Set $m_r=M_p(2r)$ and $b_n=\Lambda(n+1)\beta_n$. If the gradient on $I$
is nonzero, let $k$ be the first index with $b_k\ne0$. Then $k+1$ is a
prime power and [the leading term and consecutive ratio](PreLean/Spine/Admission/PAHVRAsymptotic.lean) satisfy

$$
\frac{m_r}{x_k^r}\longrightarrow b_k,\qquad
\frac{m_{r+1}}{m_r}\longrightarrow x_k=(k+1)^{-2}.
$$

Every sufficiently late response is nonzero for this polynomial.
An [invertible arithmetic cutoff](PreLean/Spine/Admission/PAHVRPNT.lean)
forces $k<N$, so the single threshold $(N+1)^{-2r}$ works for all $p$ on
$I$. Falling below or meeting that threshold infinitely often is equivalent
to vanishing of the gradient. The starting index for strict separation can
depend on $p$.

If the jets are algebraically dependent over $\mathbb Q$, a
[nonzero relation of least degree](PreLean/Spine/Admission/PAHVRRelation.lean)
has nonzero evaluated partial derivatives at every variable that occurs
in it. Applying the results above yields three
[equivalent criteria for algebraic independence](PreLean/Spine/Admission/PAHVRPNT.lean).
Each criterion quantifies over every finite set $I$ and every polynomial
relation $p(Z)=0$ supported on $I$.

* `algebraicIndependent_iff_ahvr_recurrence` requires $m_r=0$ infinitely often.
* `algebraicIndependent_iff_ahvr_small_subsequences` requires
  $|m_r|<\varepsilon a^{-2r}$ infinitely often for each prime power $a$
  and each $\varepsilon>0$. The subsequence may depend on both.
* `algebraicIndependent_iff_ahvr_diagonal` uses the single explicit test
  $|m_r|\le (r+1)^{-2r}$ infinitely often.

The equivalences leave the arithmetic smallness condition open.
Numerical algebraic independence of the evaluated jets remains unproved.

### Reconstruction using powers of one prime

For each first coordinate $k$ occurring in $I$, include all logarithmic
orders from zero through the highest order present at $k$. Write $J$ for
this [completed coordinate set](PreLean/Spine/Admission/PAHVRPadding.lean)
and $d=|J|$. Extend the gradient by zero on $J\setminus I$.

Fix **any** prime $\ell$ and offsets $b,B\ge 0$. Use the consecutive
powers $u_j=\ell^{b+1+j}$ for $0\le j<d$. The following $d$ restricted
moments recover the entire gradient.

$$
Y_r=\sum_{j=0}^{d-1}\Lambda(u_j)\beta_{u_j-1}
        u_j^{-2(B+1+r)},\qquad 0\le r<d .
$$

For example, $I=\{(0,0),(0,1),(1,0)\}$ has $d=3$. Taking $\ell=2$ and
$b=B=0$ uses just $2,4,8$ at shifts $2,4,6$. If $I$ already contains all
lower orders then $d=|I|$, attaining the dimension bound for complex-linear
recovery. For sets with gaps the completed size is a sufficient bound.

* [`gpPowerRow_step`](PreLean/Spine/Admission/PAHVRGeometric.lean) expands
  the shift $\log u\mapsto\log u+\log\ell$ by the binomial theorem.
  The rows form an orbit of a linear map on $d$ coordinates.
* [`orbit_zero_of_prefix`](PreLean/Spine/Admission/PAHVROrbit.lean)
  propagates $d$ consecutive zeros along the orbit. A5 separates the
  coordinates on the resulting infinite set. The positive weights preserve
  [invertibility of the block](PreLean/Spine/Admission/PAHVRPowerBasis.lean).
* The [shifted Vandermonde matrix](PreLean/Spine/Admission/PAHVRVandermonde.lean)
  on the distinct nodes $u_j^{-2}$ converts these weighted coefficients
  to $Y$. [`ahvrPowerDecode_exact`](PreLean/Spine/Admission/PAHVRPowerMoments.lean)
  inverts both steps, then restricts to $I$.

The restricted moments use gradient-dependent coefficients. They need
only one prime, while the full AHVR moments include every prime power.
[`pTransform_from_power_block` and `ahvr_spectrum_from_power_block`](PreLean/Spine/Admission/PAHVRPowerMoments.lean)
recover $P_p(z)$ for $|z|<1$ and the corrected spectral response through
the decoded gradient. The coordinate transforms and the full zero sums
retain their original definitions.

### An explicit exponential test

If the gradient is nonzero, at least one of $2,4,\ldots,2^d$ has a
nonzero weighted coefficient. In particular the first surviving prime
power satisfies $k+1\le 2^d$. The leading-term limit gives
[`ahvr_explicit_threshold`](PreLean/Spine/Admission/PAHVRPNT.lean).

$$
\left(|M_p(2r)|\le (2^d+1)^{-2r}\ \text{for infinitely many }r\right)
\quad\Longleftrightarrow\quad
\left(\forall i\in I,\ g_i=0\right).
$$

The base depends only on the finite coordinate set. For fixed $d$ and
$r>2^d$, this allows larger errors than the diagonal test.
[`algebraicIndependent_iff_ahvr_exponential`](PreLean/Spine/Admission/PAHVRPNT.lean)
takes $I$ to be the variables occurring in each polynomial. Algebraic
independence over $\mathbb Q$ is equivalent to the displayed smallness
condition holding for every relation $p(Z)=0$. Establishing that
condition remains open.
