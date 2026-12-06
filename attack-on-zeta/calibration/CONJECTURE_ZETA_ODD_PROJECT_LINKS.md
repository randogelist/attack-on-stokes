# CONJECTURE_ZETA_ODD: arithmetic meaning and project endpoint links

Date: 6 December 2026  
Branch: main  
Target: B-Tier  
Inspected source: `926f9d9a748fa7ed10087f834a2ff391873fc35b`

## Main identification

The frozen conjecture is a statement that the analytic capacity of the
canonical Euler–Hankel sections outgrows their reduced arithmetic height.
It is exactly saturation to one of the project GP correction score for
explicit denominator-weighted rational Gram models. Its unresolved
arithmetic content is an unbounded ratio of a primitive determinant gcd
and positive Hankel minors.

The name and definition of `CONJECTURE_ZETA_ODD` are unchanged. The links
below identify the existing anchor; they do not add fields to it.

The implication

\[
\mathrm{CONJECTURE\_ZETA\_ODD}
\Longrightarrow\forall k\ge1,\quad\zeta(2k+1)\notin\mathbb Q
\]

has a matching native worker-1 work pass at source
`42a9af5999d3b5adf003f981a67a9e2f2487303c`.
The structural construction and implication print only `propext`,
`Classical.choice`, and `Quot.sound`; the closed axiom-input theorem also
prints only the one research axiom `conjectureZetaOdd`.
See [the exact record](CONJECTURE_ZETA_ODD_UNIFORM_WORK01.json) and
[native job](https://github.com/randogelist/test/actions/runs/47695925083/job/146228828170).
The new adapters and on-paper identifications in this document have their
own evidence boundary; that pass does not certify later source additions.

## 1. One fixed arithmetic quantity

Fix a weight k≥1. Put s=2k+1 and let L_{k,J} and rho_{k,J,n} be the
literal canonical Euler sums and determinant roots. The index n is a
degree index; the original pencil has dimension n+1.

Write

\[
e_{k,J,n}=\zeta(s)-\rho_{k,J,n},\qquad
\delta_{k,J,n}=\rho_{k,J+1,n}-\rho_{k,J,n},\qquad
q_{k,J,n}=\operatorname{den}(\rho_{k,J,n}).
\]

The constructed moment and variational identities give

\[
0<e_{k,J+1,n}\le\tfrac12e_{k,J,n},\qquad
\tfrac12e_{k,J,n}\le\delta_{k,J,n}<e_{k,J,n}.
\]

The conjecture is exactly

\[
\boxed{\forall k\ge1\;\forall B\in\mathbb N_{\ge1}\;
\exists J,n:\quad B\gamma_{k,J,n}<1,\qquad
\gamma_{k,J,n}=q_{k,J+1,n}\delta_{k,J,n}.}
\tag{1}
\]

For each fixed weight, this is equivalent to

\[
\inf\gamma=0
\iff\sup\gamma^{-1}=+\infty
\iff\sup\frac1{1+\gamma}=1
\iff\inf\frac{\gamma}{1+\gamma}=0.
\tag{2}
\]

Each extremum in (2) is over J,n at that fixed k. A supremum over all
weights together would be too weak. The existing diagonal-certificate
equivalence supplies finite arrays of pairs for the first N weights at
budget N; it does not require the same pair for every weight.

If K_{k,J,n}=1/e_{k,J,n} is the actual inverse Gram mass, then

\[
\frac{q_{k,J+1,n}}{2K_{k,J,n}}
\le\gamma_{k,J,n}<\frac{q_{k,J+1,n}}{K_{k,J,n}}.
\]

Thus (1) is also equivalent to unbounded K_{k,J,n}/q_{k,J+1,n}.
The advanced reduced denominator is essential in this comparison.

## 2. A necessary arithmetic transition between adjacent roots

Write the two roots in lowest terms as p_0/q_0<p_1/q_1, and set

\[
\Delta=p_1q_0-p_0q_1>0,\qquad h=\gcd(q_0,q_1).
\]

Then

\[
\gamma=\frac{\Delta}{q_0},\qquad
\gcd(\Delta,q_0)=\gcd(\Delta,q_1)=h.
\]

Consequently, a=q_0/h and c=Delta/h are coprime positive integers and
gamma=c/a is already reduced. The exact largest natural budget accepted
by that one pair is

\[
\boxed{\left\lfloor\frac{q_0-1}{\Delta}\right\rfloor
=\left\lfloor\frac{a-1}{c}\right\rfloor.}
\tag{3}
\]

Every successful budget B forces q_0/gcd(q_0,q_1)>B. In particular,

\[
\boxed{q_0\mid q_1\quad\Longrightarrow\quad\gamma\ge1.}
\tag{4}
\]

Such a pair fails even budget one. Denominators must therefore do more
than increase: sufficiently much of the old reduced denominator must
disappear from the next reduced denominator, relative to the primitive
cross-numerator c. This is a necessary condition, not a sufficient one.
The new `UniformAdjacentPrimitiveArithmetic` source proves the
nondivisibility consequence directly from a finite adjacent check.

The converse from irrationality to this conjecture is not supplied by the
structural inequalities. For example,

\[
\alpha=\sum_{j\ge0}2^{-2^j},\qquad
r_J=\sum_{j\le J}2^{-2^j}
\]

has positive errors with half contraction and an irrational limit, but
den(r_{J+1})(r_{J+1}-r_J)=1 for every J. This blocks a generic converse;
it does not settle a converse for the special canonical zeta family.
The complete argument and the gcd calculation are in the
[arithmetic identification](CZO_ARITHMETIC_IDENTIFICATION_RESEARCH.md).

## 3. Exact identification with primitive Hankel content

Suppress k and put d_j=L_{j+1}-L_j. The positive moment model gives

\[
D_{J,r}=\det[d_{J+i+j}]_{i,j<r}>0,\qquad
K_{J,n}=\det[d_{J+i+j}-d_{J+i+j+1}]_{i,j<n}>0,
\]

with empty determinants equal to one. The Schur complement and
Desnanot–Jacobi identities give

\[
\delta_{J,n}=
\frac{D_{J,n+1}D_{J+1,n}}{K_{J,n}K_{J+1,n}}.
\tag{5}
\]

Choose any positive integer M clearing the finitely many Euler sums
used by the two sections. Define ell_j=ML_j, t_j=Md_j and the positive
integer determinants

\[
U_{J,r}=\det[t_{J+i+j}]_{i,j<r},\qquad
V_{J,n}=\det[t_{J+i+j}-t_{J+i+j+1}]_{i,j<n}.
\]

For n≥1 let Atilde be the matrix defining V and c=(t_J,...,t_{J+n-1}).
Put

\[
P_{J,n}=\ell_JV_{J,n}+c^T\operatorname{adj}(\widetilde A)c,
\qquad g_{J,n}=\gcd(|P_{J,n}|,MV_{J,n}).
\]

For n=0 take V=1 and P=ell_J. The literal root is P/(MV), so
q=MV/g. Substituting into (5) cancels the advanced determinant exactly:

\[
\boxed{\gamma_{k,J,n}
=\frac{U_{k,J,n+1}U_{k,J+1,n}}
       {g_{k,J+1,n}V_{k,J,n}}.}
\tag{6}
\]

The useful equivalent arithmetic target is therefore

\[
\boxed{\forall k\ge1:\quad
\sup_{J,n}\frac{g_{k,J+1,n}V_{k,J,n}}
{U_{k,J,n+1}U_{k,J+1,n}}=+\infty.}
\tag{7}
\]

This is the primitive-content form of the same anchor. It exposes the
quantity a prime or p-adic endpoint would have to control. Increasing M
cannot help: numerator and denominator of (7) scale by the same power
M^{2n+1}. The proof, including n=0 and the rescaling calculation, is in
the arithmetic identification note.

## 4. A literal GGH/GP variational instance

For one section, let u be the all-ones vector and
L=[L_{k,J+i+j}]_{0≤i,j≤n}. Define the rational matrix

\[
Q=q_{k,J+1,n}(\rho_{k,J+1,n}uu^T-L).
\]

The actual error-minimum identities imply Q is positive definite and

\[
\min_{u^Ta=1}a^TQa=\gamma,
\qquad g=u^TQ^{-1}u=\gamma^{-1}.
\tag{8}
\]

Use the Q-inner product on X=R^{n+1}, Y=R, L_op(a)=u^Ta, and residual
r=1. The adjoint is L_op^*(t)=tQ^{-1}u. The normal equation has the
explicit solution z=1/(1+g). The project's GP correction functional is

\[
\mathcal S(a)=1-(1-u^Ta)^2-a^TQa.
\]

`Spine/M04/DualGP.lean` supplies `packetScore_completion`,
`packetScore_le_normalMass`, and `packetScore_optimum`. For this literal
instance the optimizer and normal mass are

\[
a_* =\frac{Q^{-1}u}{1+g},\qquad
\boxed{\max_a\mathcal S(a)=\frac{g}{1+g}
=\frac1{1+\gamma}=\sigma.}
\tag{9}
\]

All coefficients and the optimizer are rational. If c=Q^{-1}u/g, then
u^Tc=1, c^TQc=gamma, and the restriction a=t c has score

\[
\mathcal S(tc)=1-(1-t)^2-\gamma t^2.
\]

Its exact completion is

\[
\mathcal S(tc)+(1+\gamma)(t-\sigma)^2=\sigma.
\tag{10}
\]

Thus a finite adjacent certificate is exactly a finite rational GP
correction whose score exceeds B/(B+1). The new
`ConjectureZetaOddGPAttachment` source proves (10), its rational optimum,
the finite witness equivalence, and

```lean
CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION
```

The full Q-Hilbert calibration (8)–(9) is a paper-level instantiation of
the actual project theorem. It is not yet a Lean transport between the
two packages. A singleton tangent library captures the optimizer with
zero tail, and a one-atom spectral packet with node sigma and weight one
satisfies the exact calibration required by
`Spine/M05/SpectralProvider.lean`.

This identifies the difference in strength precisely: the existing GGH
finite-Gram premise requires a positive floor eta. The conjecture requires
scores above B/(B+1) for every budget B, hence saturation to one, with the
actual reduced denominator already built into Q. A fixed positive floor
does not supply this stronger arithmetic statement. No PDE admission or
pointwise trace coverage is inferred from this finite model.

## 5. The same canonical roots are exterior Gauss–Padé approximants

Let c_k=2^{2k}/(2^{2k}-1) and

\[
d\nu_{k,J}(u)=(1-u)^J\frac{(-\log u)^{2k}}{(2k)!}\,du,
\qquad 0<u<1.
\]

The literal moment identity and the substitution Q(u)=P((1-u)/2) give

\[
\boxed{e_{k,J,n}=c_k2^{-J}
\Lambda_n\left(\frac{d\nu_{k,J}}{1+u},-1\right).}
\tag{11}
\]

The moments of nu are rational finite differences of reciprocal odd
powers. Its monic orthogonal polynomial pi_n has rational coefficients,
and the minimizer is pi_n(u)/pi_n(-1). At k=1,J=0 these are precisely the
project's reflected reciprocal-cube approximants, not its endpoint-at-one
approximants. The existing general theorem
`Zeta3EulerMomentBridge.moment_euler_iterate_eval_one` applies to every
exponent and gives the finite Euler-operator ladder for these moments.

For n≥1 put

\[
A=[m_{i+j}]_{0\le i,j<n},\qquad
B=[m_{i+j+1}]_{0\le i,j<n},\qquad
b=(m_i)_{0\le i<n}.
\]

These Galerkin matrices have dimension n; the original canonical pencil
has dimension n+1. The exact rational readout is

\[
\rho_{k,J,n}=L_{k,J}+c_k2^{-J}b^T(A+B)^{-1}b.
\]

The actual multiplication compression T=A^{-1}B satisfies 0<T<I in
the A-inner product, so its resolvent at the exterior point is uniformly
regular. Analytic approximation is already available; (7) is the
additional arithmetic comparison. The complete Galerkin, Padé, and GP
derivations are in the [Hilbert endpoint note](CZO_HILBERT_ENDPOINT_RESEARCH.md).

## 6. Direct links to existing arithmetic endpoints

The new adapters preserve the actual odd-zeta readout and retain any
phase package needed to identify a specific residue checker.

| Existing endpoint | Link from the anchor | Direction and scope |
|---|---|---|
| `Intermediate.SmallIntegerForms` | Actual advanced numerators and denominators give positive residuals tending to zero | CZO implies it at every odd weight |
| `Frontdoor.QuadraticWitness` | Budget (t+3)^2 gives residual below 1/(t+3)^2 | Direct uniform adapter; no claim that zeta is a Frontdoor digit-series member |
| `FactorialSeparation.irrational_iff_cofinalFactorialSeparation` | Uniform factorial separation follows from the uniform irrationality receiver | The factorial endpoint is equivalent to the conclusion; no converse to CZO is asserted |
| `ZETA7_CARRY_IFF`, `ZETA7_WINDOW_ESCAPE_IFF` | Specialize to k=3 | Carry and window conditions are equivalent to zeta(7) irrationality |
| `ZETA7_DIAGONAL_EULER_IFF` | Specialize to the fixed-depth Euler checker | Equivalent to zeta(7) irrationality |
| `ZETA7_RESIDUE_COFINAL_IFF`, `ZETA7_SQUARE_RESIDUE_COFINAL_IFF` | Apply with the same `PhaseData 3` | The phase package remains explicit |
| `ADJACENT_ADMISSION_IFF_COFINAL_ARITHMETIC_SLOPES` | Use constructed positive costs | Exact equivalent description of CZO, separately at each weight |

For the first two rows, the finite estimate is

\[
0<q_{k,J+1,n}\zeta(2k+1)-p_{k,J+1,n}
\le\gamma_{k,J,n}<1/B.
\]

This enters the existing integer-form soundness receiver directly.
It does not first assume the irrationality conclusion to obtain a new
arbitrary approximation family.

## 7. QQRH and AHVRPNT: the exact remaining bridge

Let d_beta=gamma_beta/(1+gamma_beta), a_k=inf_beta d_beta, and for each
actual designated zero rho define

\[
b_\rho=\frac{(\Re\rho-1/2)^2}{(\Re\rho-1/2)^2+(\Im\rho)^2},
\qquad b_\Lambda=\sup(\{0\}\cup\{b_\rho\}).
\]

At the center set b_rho=0. The actual wedge predicate gives

\[
\mathrm{QQRH}_\Lambda(\gamma_\beta^{-1/2})
\iff b_\Lambda\le d_\beta,
\qquad
\forall\beta\ \mathrm{QQRH}_\Lambda(\gamma_\beta^{-1/2})
\iff b_\Lambda\le a_k.
\tag{12}
\]

The inequality goes in the wrong direction for deriving admission from
RH: b_Lambda=0 does not force a_k=0. Conversely, admission supplies
a_k=0 but not the comparison in (12). The established uniform certified
attachment is exactly

\[
\boxed{\text{uniform QQRH-certified admission}
\iff\mathrm{CONJECTURE\_ZETA\_ODD}\land\mathrm{AllSlopeQQRH}.}
\tag{13}
\]

The new adapter removes the external cost-positivity premise from (13)
using the constructed canonical structure. It preserves the conjunction.

Actual HVR/PLSI donors provide independently meaningful moment, germ,
zero-divisor, and resolvent-exhaustion receivers. In particular,
`AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE` and
`ACTUAL_SQUARE_ZERO_LINE_OF_COFINAL_VARIATION` retain their actual-function
identification hypotheses. The selected sharp AHVRPNT input concerns
fixed characters and tests. None of the inspected signatures bounds the
primitive gcd in (7).

A concrete candidate for the missing comparison is available. Let E_N
be the actual finite Riesz/Bernstein cancellation defect for a fixed
completion and prescribed cutoff, and let e_N=E_N/(1+E_N). With n still
the degree index, define the finite rational minimum

\[
a_k(N)=\min_{J+n+1\le N}d_{k,J,n},\qquad N\ge1.
\]

The proposed additional theorem would be

\[
\boxed{a_k(N)\le A_k\left(e_N+\frac1{N+1}\right)
\quad(N\ge N_k).}
\tag{OPEN}
\]

Its cutoff, completion, constants, and depth convention must be fixed in
the statement. Under the donor's full hypotheses, canonical RH yields
e_N→0, so this estimate would imply CZO. The inequality is not established
by the current identities. Writing adjacent integral pencils as A_i X-B_i,
g_i=gcd(A_i,|B_i|), and C=A_0B_1-B_0A_1>0, it asks for an actual section
of the prescribed depth with

\[
\frac{A_0g_1}{C}\ge\frac{1-\varepsilon_N}{\varepsilon_N},
\qquad\varepsilon_N=A_k(e_N+1/(N+1))<1.
\]

That is a precise analytic-to-integer-content problem. The
[QQRH/HVR/AHVRPNT source review](CZO_QQRH_ENDPOINT_RESEARCH.md) records the
actual donor signatures, their assumptions, admitted endpoint inhabitants,
and the finite Riesz proposal separately.

## 8. A useful restriction on where witnesses can occur

The existing seventh-zeta degree-escape argument extends on paper to
every fixed k≥2. The prime pole has order s=2k+1; the exceptional Jacobi
factor is independent of s. Together with the positive-moment lower
bound, the elementary dyadic prime estimate gives

\[
\boxed{J\to\infty,\ n=o(J)\quad\Longrightarrow\quad
\liminf\frac{\log\gamma_{k,J,n}}J
\ge\frac{2(k-1)}3\log2>0.}
\tag{14}
\]

Thus fixed or sublinear degree cannot furnish cofinal witnesses for
zeta(5), zeta(7), and higher odd weights. A successful construction must
use growing degree; when J grows, successful pairs eventually require
n≥c(k)J for some positive c(k). Bounded J with n→infinity remains a
separate possible route. The argument does not prove that comparable
degree suffices, and its displayed elementary bound gives only zero
at k=1. No positive zeta(3) obstruction is claimed from that bound.

The most useful next target is therefore (7) in a degree-growing regime:
prove that the actual primitive gcd and the previous positive minor
outgrow the two numerator minors. GP saturation, the integer-form
receiver, and the all-odd irrationality implication then connect through
the displayed identities without adding another research assumption.

## 9. New source and evidence map

| Source | Content |
|---|---|
| [UniformAdjacentPrimitiveArithmetic.lean](../OddZetaConditional/UniformAdjacentPrimitiveArithmetic.lean) | Finite certificate forces nonnested reduced denominators |
| [ConjectureZetaOddGPAttachment.lean](../OddZetaConditional/ConjectureZetaOddGPAttachment.lean) | Exact rational GP completion, optimum, and saturation equivalence |
| [ConjectureZetaOddIntegerForms.lean](../OddZetaConditional/ConjectureZetaOddIntegerForms.lean) | Direct actual-root adapters into integer forms and Frontdoor witnesses |
| [ConjectureZetaOddProjectAttachments.lean](../OddZetaConditional/ConjectureZetaOddProjectAttachments.lean) | Factorial, carry, window, residue, score, and QQRH compositions |
| [ConjectureZetaOddProjectAttachmentsWorkCheck.lean](../OddZetaConditional/ConjectureZetaOddProjectAttachmentsWorkCheck.lean) | Exact signatures and axiom readouts for assigned native checking |

The full determinant/content identities, exterior Padé identification,
Q-Hilbert transport, and uniform degree restriction are B-Tier paper
derivations. The new Lean modules are prepared proof source until matching
native diagnostics verify them. The conjecture itself remains open.

The attachment work target was submitted at source
`5d0c565fac542b2a8f37fa565189eccae09246c8` to assigned worker 1.
The [request and evidence record](CONJECTURE_ZETA_ODD_PROJECT_LINKS_WORK01.json)
binds it to [the native-worker job](https://github.com/randogelist/test/actions/runs/47698263855/job/146236201712).
A later request-bound diagnostic read recovered native build exit 1.
The direct integer-form and primitive-denominator modules built; the target
stopped on a scalar simplification and duplicate legacy/native donor declarations.
The matching record preserves those diagnostics and the prepared repairs.
The original uniform pass above remains independent of this attachment check.

The subsequent repair at `e9589cb24809632301b2ca0ce0a4a32f2a111519`
compiled the scalar GP module and the forwarded endpoint modules, then
stopped at inherited API/namespace errors in the native HVR packet module.
The [repair record](CONJECTURE_ZETA_ODD_PROJECT_LINKS_REPAIR_WORK01.json)
preserves its exact binding and diagnostics.

The [conjecturized closure chain](../CONJECTURIZED_CLOSURE_CHAIN.md)
adds explicitly named reverse and cross-project assumptions. Its
goal-to-QQRH/PLSI equivalences are conditional on those assumptions and
the selected existing project axiom packages.
