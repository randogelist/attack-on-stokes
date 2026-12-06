# Uniform odd-zeta admission and QQRH

The base uniform arithmetic conjecture in this attachment is now anchored
as [CONJECTURE_ZETA_ODD](../CONJECTURE_ZETA_ODD.md). The QQRH-certified
condition remains its conjunction with all-slope QQRH.

## Scope and evidence

This B-Tier attachment extends
[the exact arithmetic/Gram/GGH equivalence chain](ODD_ZETA_EQUIVALENCE_CHAIN.md).
The source snapshot inspected here is
`randogelist/attack-on-stokes@de8442bbac502ec146b73e3309c649074ebcdbeb`.

There are three different results:

1. An exact identity turns the denominator-sensitive arithmetic score into
   the literal native QQRH slope cutoff. The admission conjecture is exactly
   cofinality of these arithmetic slopes.
2. Assuming admission, actual QQRH on this cofinal grid is equivalent to
   actual QQRH at every positive slope. This preserves the canonical zeta
   predicate and does not identify an auxiliary function with zeta.
3. An explicit arithmetic resolvent has a sharp shifted-Herglotz boundary
   exactly equivalent to admission. A new comparison with actual finite
   Riesz data would be needed to obtain an implication from QQRH alone.

The new Lean files contain proof bodies with ordinary hypotheses:

- [UniformAdjacentQQRHAttachment.lean](../OddZetaConditional/UniformAdjacentQQRHAttachment.lean)
- [Zeta7QQRHAttachment.lean](../OddZetaConditional/Zeta7QQRHAttachment.lean)

**PREPARED_SOURCE:** these files have received static inspection only.
No Lean execution, native pass, or final certification is claimed. The
infinite resolvent, polynomial sequence, and analytic comparison below are
on-paper derivations. No research axiom is added. The existing project goal
and provider pin are unchanged.

## 1. Retained arithmetic data

Fix odd \(s\ge3\). For a finite Euler--Hankel block
\(\beta=(J,n)\), \(J\ge0,n\ge1\), retain the reduced roots
\[
\rho_0=p_0/q_0,\qquad \rho_1=p_1/q_1,\qquad q_0,q_1>0,
\]
and the positive cross-numerator and cost
\[
\Delta_\beta=p_1q_0-p_0q_1>0,\qquad
\gamma_\beta=q_1(\rho_1-\rho_0)=\frac{\Delta_\beta}{q_0}>0.
\]
The exact rational GGH score and defect are
\[
\sigma_\beta=\frac1{1+\gamma_\beta}
=\frac{q_0}{q_0+\Delta_\beta},\qquad
d_\beta=1-\sigma_\beta
=\frac{\Delta_\beta}{q_0+\Delta_\beta}\in(0,1).
\]
All these are computed from the actual rational roots, including their
reduced denominators. They are not freely chosen spectral parameters.

The fixed-weight conjecture is
\[
\tag{U_s}
\forall B\in\mathbb N_{\ge1}\ \exists\beta:\quad B\gamma_\beta<1.
\]
The uniform conjecture \(\mathbf U\) asserts \(U_s\) for every odd
\(s\ge3\). The earlier positivity and half-contraction identities prove
\(U_s\Rightarrow\zeta(s)\notin\mathbb Q\). No converse is asserted.

## 2. The exact native QQRH cutoff appears

The inspected native definition is
\[
\operatorname{slopeCutoff}(m)=\frac{1-m^2}{1+m^2}.
\]
Define the arithmetic slope
\[
\boxed{m_\beta=\gamma_\beta^{-1/2}
=\sqrt{q_0/\Delta_\beta}.}
\]
Its square is rational. The score/cutoff calculation is exact:
\[
\sigma_\beta=\frac{m_\beta^2}{1+m_\beta^2},\qquad
\boxed{\operatorname{slopeCutoff}(m_\beta)
=1-2\sigma_\beta=2d_\beta-1.}
\]
For every finite budget \(B\ge1\),
\[
\boxed{
\begin{aligned}
B\Delta_\beta<q_0
&\iff B\gamma_\beta<1\\
&\iff m_\beta^2>B\\
&\iff m_\beta>\sqrt B\\
&\iff \operatorname{slopeCutoff}(m_\beta)
       <\frac{1-B}{1+B}.
\end{aligned}}
\]
Thus a rational integer certificate gives an exact certified QQRH
parameter, without numerical square-root comparisons. It does not by
itself assert QQRH at that parameter.

Taking all budgets gives
\[
\boxed{
U_s
\iff \sup_\beta m_\beta=\infty
\iff \inf_\beta\operatorname{slopeCutoff}(m_\beta)=-1
\iff \sup_\beta\sigma_\beta=1.
}
\]
For the forward cofinality implication, given \(M>0\), choose a natural
\(B>M^2\), then a certificate at budget \(B\). Conversely, a slope
larger than \(\sqrt B\) gives that budget's certificate.

This is the exact numerical interface with the native angular cutoff.
It identifies a coordinate, not the underlying zero divisor or angular
profile.

## 3. Actual QQRH attaches by cofinal sampling

For the Riemann zeta function, the inspected native predicate is
\[
\mathrm{QQRH}(m):\quad
0<\Re z<1,\quad
|\Im z|<m|\Re z-1/2|
\quad\Longrightarrow\quad\zeta(z)\ne0.
\]
For an actual completed-family datum \(\Lambda\), use the corresponding
designated-zero predicate \(\mathrm{QQRH}_\Lambda(m)\).

The literal wedge definition proves the monotonicity
\[
0<m\le M,\quad\mathrm{QQRH}_\Lambda(M)
\quad\Longrightarrow\quad\mathrm{QQRH}_\Lambda(m).
\]
Therefore, assuming \(U_s\),
\[
\boxed{
\bigl[\forall m>0,\ \mathrm{QQRH}_\Lambda(m)\bigr]
\iff
\bigl[\forall\beta,\ \mathrm{QQRH}_\Lambda(m_\beta)\bigr].
}
\]
Every fixed slope lies below an arithmetic sample; the larger sampled
wedge excludes every zero in the smaller wedge. This proof uses neither
a resolvent identification nor any zero estimate.

Under the actual RH/all-slope identification, this becomes
\[
\boxed{
U_s\quad\Longrightarrow\quad
\left(\mathrm{RH}_\Lambda
\iff\forall\beta,\mathrm{QQRH}_\Lambda(m_\beta)\right).
}
\]
The needed identification must be supplied with its existing hypotheses.
The new module does not obtain it by invoking an inhabited endpoint axiom.

### A single exact conjunction statement

Define QQRH-certified arithmetic admission by
\[
\tag{Q_s}
\forall B\ge1\ \exists\beta:\quad
B\Delta_\beta<q_0
\quad\text{and}\quad\mathrm{QQRH}(m_\beta).
\]
Then, without assuming \(U_s\) in advance,
\[
\boxed{
Q_s\iff
\left(U_s\ \text{and}\ \forall m>0,\mathrm{QQRH}(m)\right).
}
\]
The forward direction retains the arithmetic checks and uses their
cofinality to transfer the accompanying QQRH assertions to every slope.
The reverse direction applies all-slope QQRH to the witnesses supplied by
\(U_s\). Consequently, under the actual RH identification,
\[
\boxed{Q_s\iff U_s\land\mathrm{RH}.}
\]
This is the strongest direct equivalence supplied by these identities.
Deleting either conjunct would require a new theorem.

One fixed odd weight with admission already provides a cofinal sampling
grid. Uniform admission supplies such a grid separately for every odd
weight; it is not necessary to combine different weights to exhaust slopes.

### A deterministic choice of sample

Order the pairs \((J,n)\) by \(J+n\), breaking ties by \(J\). For each
budget \(B\), search for the first exact integer inequality
\(B\Delta<q_0\). Under \(U_s\), this search terminates and selects
\(\beta_s(B)\) with \(m_{\beta_s(B)}>\sqrt B\). Thus an entire cofinal
QQRH sampling grid can be selected using rational finite checks. Search
termination remains conditional on admission.

## 4. Composition with the actual finite Riesz/QQRH identities

The existing on-paper source
[UNIVERSAL_FINITE_RIESZ_QQRH_SLOPE_TRANSPORT.md](../../langlands-assembly/UNIVERSAL_FINITE_RIESZ_QQRH_SLOPE_TRANSPORT.md)
retains actual nonzero entire completions of order at most one, their
reflected/dual arithmetic data, actual logarithmic derivatives, finite
known pole corrections, and exact designated-zero correspondence. It
chooses a regular anchor in the absolute-convergence region. These are
substantive analytic providers, not consequences of an abstract endpoint
type.

For that actual realization, its finite coefficients
\(Q_{\Lambda,\theta,k}\), with
\(\theta(m)=2\arctan(m)/\pi\), satisfy
\[
\mathrm{QQRH}_\Lambda(m)
\iff
\limsup_{k\to\infty}|Q_{\Lambda,\theta(m),k}|^{1/k}\le1.
\]
They are computed from one literal finite third-order Riesz/Bernstein row
at cutoff \(X_k=\lceil e^{4k}\rceil\). The source's simultaneous error
bound is \(6C_\Lambda(16e^{-4})^k\), uniformly in slope.

Under \(U_s\), the actual canonical chain therefore extends to
\[
\boxed{
\begin{aligned}
\mathrm{RH}_\Lambda
&\iff\forall\beta,\mathrm{QQRH}_\Lambda(m_\beta)\\
&\iff\forall\beta,\
  \limsup_k|Q_{\Lambda,\theta(m_\beta),k}|^{1/k}\le1.
\end{aligned}}
\]
The source also proves the genuinely uniform statement
\[
\Gamma_C(\Lambda)
=\max\!\left(1,\limsup_k
 [\sup_{m>0}|Q_{\Lambda,\theta(m),k}|]^{1/k}\right).
\]
Because the arithmetic slopes are cofinal under \(U_s\), its same
composition bound and continuity at \(\theta=1\) give
\[
\Gamma_C(\Lambda)
=\max\!\left(1,\limsup_k
 [\sup_\beta|Q_{\Lambda,\theta(m_\beta),k}|]^{1/k}\right).
\]
The source's RH criterion is \(\Gamma_C(\Lambda)=1\). This equality of
uniform root rates uses the actual analytic transport theorem; merely
knowing each fixed-slope limit would not justify an arbitrary exchange
of a supremum and a limit.

These are canonical QQRH assertions sampled at arithmetic parameters.
They do not identify the finite Riesz coefficients with the reduced
Euler--Hankel denominators.

## 5. An exact shifted RR--Herglotz boundary

Enumerate the finite blocks as \(\beta_j\), \(j\ge1\), and give every
block positive weight \(w_j=2^{-j}\). Let
\[
\nu_s=\sum_{j\ge1}w_j\delta_{d_j},\qquad
a_s=\inf_jd_j\in[0,1),\qquad
\mathcal D_s=\operatorname{diag}(d_j).
\]
Define
\[
\boxed{
F_s(z)=\sum_{j\ge1}\frac{w_j}{d_j-z}
=\langle h,(\mathcal D_s-zI)^{-1}h\rangle,
\qquad h_j=\sqrt{w_j}.
}
\]
The inner-product convention is conjugate-linear in its first argument.
The series is normally convergent on the upper half-plane and
\(|F_s(z)|\le1/\Im z\). Each summand has positive imaginary part there,
so \(F_s\) is always Herglotz. Here Herglotz means holomorphic with
nonnegative imaginary part.

The informative test is the shifted function
\[
\boxed{R_{s,t}(z)=zF_s(t+z),\qquad t\ge0.}
\]
Its exact criterion is
\[
\boxed{
R_{s,t}\text{ is Herglotz on }\mathbb C_+
\iff\forall j,\ d_j\ge t
\iff t\le a_s.
}
\]

### Proof of both directions

Using \(\sum_jw_j=1\),
\[
1+(\zeta-t)F_s(\zeta)
=\sum_jw_j\frac{d_j-t}{d_j-\zeta}.
\]
If every \(d_j\ge t\), each summand has nonnegative imaginary part.
Translate \(\zeta=t+z\) and remove the real constant to obtain the
Herglotz property of \(R_{s,t}\).

Conversely, suppose an atom \(d_{j_0}<t\) is present. Write
\(h_0=t-d_{j_0}>0\) and \(w_0=w_{j_0}>0\). At
\(\zeta=d_{j_0}+iy\), that atom contributes \(-w_0h_0/y\) to the
imaginary part. Every other atom below \(t\) contributes nonpositively.
For atoms above \(t\), the numerator \(d_j-t\) is at most one and
\(d_j-d_{j_0}\ge h_0\). Hence
\[
\Im\bigl(1+(\zeta-t)F_s(\zeta)\bigr)
\le-\frac{w_0h_0}{y}+\frac{y}{h_0^2}<0
\]
for sufficiently small \(y>0\). This proves necessity even if atoms
accumulate or coincide.

For a rational threshold and a rational known atom, the witness is
explicitly rational. Put
\[
A=w_0h_0^3,\qquad y=\frac{A}{1+A}.
\]
Since \(y^2<A\), the shifted witness
\(z=-h_0+iy\in\mathbb Q+i\mathbb Q_{>0}\) has
\(\Im R_{s,t}(z)<0\). No computation of the remaining infinite sum is
needed to certify that sign.

### Arithmetic admission is the sharp boundary

The finite threshold identity is
\[
B\gamma_j<1\iff d_j<\frac1{B+1}.
\]
Consequently,
\[
\boxed{
\exists j:\ B\Delta_j<q_{0,j}
\iff
zF_s\!\left(z+\frac1{B+1}\right)
\text{ fails to be Herglotz}.
}
\]
Taking all budgets gives
\[
\boxed{
U_s
\iff a_s=0
\iff\{t\ge0:R_{s,t}\text{ is Herglotz}\}=\{0\}.
}
\]
The polarity is essential: admission excludes every positive gap by
failure of the corresponding shifted positivity test. Herglotz positivity
at shift zero is automatic and cannot prove admission.

## 6. Literal finite integer-polynomial logarithmic derivatives

Set
\[
F_{s,N}(z)=\sum_{j=1}^N\frac{2^{-j}}{d_j-z},\qquad
P_{s,N}(z)=\prod_{j=1}^N
 \bigl((q_{0,j}+\Delta_j)z-\Delta_j\bigr)^{2^{N-j}}.
\]
Then \(P_{s,N}\in\mathbb Z[z]\), its degree is \(2^N-1\), and
\[
\boxed{F_{s,N}(z)=-2^{-N}\frac{P_{s,N}'(z)}{P_{s,N}(z)}.}
\]
The zeros of this explicit integer polynomial are exactly the included
rational defects \(d_j\), with the displayed positive multiplicities.
Repeated defects simply combine their multiplicities. Also
\[
|F_s(z)-F_{s,N}(z)|\le\frac{2^{-N}}{\Im z},\qquad \Im z>0.
\]
The finite mass is \(W_N=1-2^{-N}\), so the correct signed identity is
\[
W_N+(z-t)F_{s,N}(z)
=\sum_{j=1}^Nw_j\frac{d_j-t}{d_j-z}.
\]
Exactly as above,
\[
zF_{s,N}(t+z)\text{ is Herglotz}
\iff\text{all zeros }d_j\text{ included in }P_{s,N}\text{ satisfy }d_j\ge t.
\]
Thus the integer certificate \(B\Delta_j<q_{0,j}\) is literally a
zero-location witness for an explicit finite logarithmic derivative.
Real-rootedness of these polynomials is automatic; it does not identify
them with completed zeta or prove any canonical zero assertion.

## 7. Spectral support, analytic continuation, and exact root growth

All weights are positive, so
\(\operatorname{supp}\nu_s=\overline{\{d_j:j\ge1\}}\). Therefore
\[
\boxed{
U_s\iff0\in\operatorname{supp}\nu_s
\iff F_s\text{ has no holomorphic continuation across }0.
}
\]
If \(a_s>0\), the series is holomorphic on \(|z|<a_s\). If
\(a_s=0\), every neighborhood of zero contains some positive atom
\(d_j\), and \(\Im F_s(d_j+iy)\ge w_j/y\to\infty\). A holomorphic
extension across zero would be bounded near that interior point, which
is impossible. There is never an atom at zero itself.

At the fixed safe center \(-1\),
\[
F_s(-1+w)=\sum_{k\ge0}A_{s,k}w^k,\qquad
A_{s,k}=\sum_{j\ge1}\frac{w_j}{(1+d_j)^{k+1}}>0.
\]
An upper bound using \(d_j\ge a_s\), and a lower bound from each fixed
atom, give
\[
\boxed{\lim_{k\to\infty}A_{s,k}^{1/k}=\frac1{1+a_s}.}
\]
Thus the exact Taylor radius is \(1+a_s\), and
\[
\boxed{
U_s\iff\text{the Taylor radius at }-1\text{ equals }1
\iff\lim_k A_{s,k}^{1/k}=1.
}
\]
This is an arithmetic boundary-growth criterion. Its coefficients are
defined by an infinite positive sum and are not asserted to be rational;
their finite truncations are rational. The analogous native Cayley root
rate is a different actual sequence, and equality of the two sequences
has not been established.

No single low-order divergence test can replace this boundary criterion.
For example, \(d_j=1/(j+1)\) and \(w_j=2^{-j}\) have \(a_s=0\) but
finite \(F_s(0^-)\). In every case here,
\[
xF_s(-x)\longrightarrow0,\qquad
y\Im F_s(iy)\longrightarrow0,
\]
because there is no atom at zero. These limits do not distinguish admission.

### Rationality produces a positive gap in every description

If \(\zeta(s)=a/b\) with \(b\ge1\), positive error of the advanced
root gives \(bq_1(\zeta(s)-\rho_1)\ge1\). The existing error bound
\(\zeta(s)-\rho_1\le\rho_1-\rho_0\) therefore implies
\[
\gamma_j\ge\frac1b,\quad
d_j\ge\frac1{b+1},\quad
m_j\le\sqrt b,\quad
\operatorname{slopeCutoff}(m_j)\ge\frac{1-b}{1+b}.
\]
Equivalently, every shift \(0\le t\le1/(b+1)\) preserves the Herglotz
property, and the Taylor radius at \(-1\) is at least
\(1+1/(b+1)\). This is the same rational-denominator obstruction in
arithmetic, angular, spectral, and analytic forms.

## 8. A concrete additional bridge that would make QQRH imply admission

Cofinal sampling attaches QQRH conditionally to \(U_s\). To derive
\(U_s\) from canonical QQRH, the remaining task must compare actual
finite arithmetic quantities on both sides.

The inspected source
[UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md](../../langlands-assembly/UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md)
provides a particularly concrete candidate. At its actual regular anchor,
define the finite Riesz/Bernstein cells using the same cutoff throughout
each row:
\[
X_N=\lceil e^{4N}\rceil,\qquad
\mathcal B_{N,j}^{(X_N)}
=\binom Nj\sum_{r=0}^{N-j}(-1)^r\binom{N-j}r
 u_{j+r}^{(X_N)}.
\]
Its nonnegative cancellation defect is
\[
E_N=\sum_{j=0}^N
\left(|\mathcal B_{N,j}^{(X_N)}|
-\Re\mathcal B_{N,j}^{(X_N)}\right),\qquad
\mathfrak e_N=\frac{E_N}{1+E_N}\in[0,1).
\]
For an actual analytically realized completion, the source proves
\[
\mathrm{RH}_\Lambda
\iff\text{all-slope QQRH}_\Lambda
\iff\liminf_NE_N=0
\iff\mathfrak e_N\to0.
\]
Indeed \(E_N\) differs by at most \(2C_\Lambda(5e^{-4})^N\) from an
exact nonnegative nondecreasing defect. Approximate rows themselves are
not asserted to be monotone. Under RH, the exact defect is zero and
\(E_N\le2C_\Lambda(5e^{-4})^N\).

On the odd-zeta side set
\[
a_s(N)=\min_{J+n\le N,\ J\ge0,\ n\ge1}
\frac{\Delta_{s,J,n}}{q_{0,s,J,n}+\Delta_{s,J,n}}.
\]
This is a nonempty finite rational minimum for \(N\ge1\), it decreases
to \(a_s\), and \(U_s\iff a_s(N)\to0\).

### Proposed one-sided comparison

For an explicitly prescribed cofinal integer reindexing \(k_s(N)\),
seek constants \(0\le C_s<\infty\) and an explicitly controlled error
\(\varepsilon_s(N)\to0\) such that, for all sufficiently large \(N\),
\[
\tag{Bridge_+}
\boxed{a_s(k_s(N))\le C_s\mathfrak e_N+\varepsilon_s(N).}
\]
Here \(k_s\), the actual completion, the anchor, and the error control
must be specified independently of the desired conclusion. Allowing an
arbitrary reindexing and error selected after assuming admission would
only repackage admission. The simplest concrete candidate is
\(k_s(N)=N\), with a prescribed vanishing tolerance, but no such bound
has been derived here.

This comparison would prove
\[
\text{all-slope QQRH}_\Lambda
\Longrightarrow U_s
\Longrightarrow\zeta(s)\notin\mathbb Q.
\]
Proving it separately for every odd \(s\ge3\) gives uniform odd-zeta
irrationality from the same canonical all-slope premise. Constants and
rates may depend on \(s\); uniformity of those constants is not required
for the statement that every odd value is irrational.

A reverse comparison
\[
\tag{Bridge_-}
\mathfrak e_N\le C'_s a_s(k_s(N))+\varepsilon'_s(N),
\qquad 0\le C'_s<\infty,\quad\varepsilon'_s(N)\to0,
\]
would additionally prove \(U_s\Rightarrow\mathrm{RH}_\Lambda\).
Both comparisons would give a genuine equivalence. For an equivalence
with the all-odd conjunction, the forward comparison is needed for every
odd weight while the reverse comparison at one fixed odd weight suffices.
These are proposed research premises, not established or standard
conjectures. A single fixed-slope QQRH assertion does not supply the
all-slope zero-defect limit used here.

A concrete stronger version fixes the same depth on both sides and an
explicit tolerance:
\[
\tag{Bridge_{linear}}
\boxed{a_s(N)\le A_s\left(\mathfrak e_N+\frac1{N+1}\right)
\quad(N\ge N_s),\qquad A_s\in\mathbb N_{\ge1}.}
\]
Under all-slope QQRH the actual Riesz defect decays exponentially, so this
would imply \(a_s(N)=O_s(1/N)\). It would provide a budget-\(B\)
certificate with \(J+n=O_s(B)\), by making \(a_s(N)<1/(B+1)\).
This is a testable quantitative strengthening of admission, and its
specific rate has not been justified by the present identities. Replacing
the tolerance by the donor's exponential error would be stronger again,
requiring certificates at depth \(O_s(\log(B+1))\); no such efficiency is
claimed. Certified evaluation of the actual finite analytic donor data
could falsify specified constants and onset parameters, but cannot
establish an all-depth bound. The arithmetic minimum is rational; the
finite Riesz/Bernstein cells need not be rational.

## 9. Native source boundaries and precise next target

The actual source definitions consulted are
[NativeEndpoints.lean](../../langlands-assembly/LanglandsAssembly/NativeEndpoints.lean)
and
[GrandRHEquivalences.lean](../../langlands-assembly/LanglandsAssembly/GrandRHEquivalences.lean).
The latter's family equivalences retain their explicit identity-package
input. The selected registry in
[ATierableAxiomEndpoints.lean](../../langlands-assembly/LanglandsAssembly/ATierableAxiomEndpoints.lean)
contains `axiom qqrhEndpoint : QQRHEndpoint`, with
`abbrev QQRHEndpoint := QQRHIdentification`. That structure already
includes all-slope QQRH as a field. It cannot supply an independent
proof of the missing arithmetic comparison. The new files import the
donor definitions and invoke no such endpoint inhabitant.

There are also analytic obstacles to simply renaming \(F_s\) as a
canonical completed-function logarithmic derivative. Under admission its
positive atomic boundary singularities accumulate at the finite point
zero. A nonzero entire completion cannot have its zeros accumulate there.
The assigned block weights are dyadic; after coincident defects are
combined, admission still gives infinitely many distinct positive atoms
of finite total mass. No finite global multiplier can turn all their
masses into positive integer multiplicities. The finite polynomial
identities above do not remove either issue. A different spectral
coordinate and a genuine actual-data identification would need their
own proofs.

The resulting two exact chains are:
\[
\boxed{
\begin{gathered}
U_s\iff\text{GGH score saturation}
\iff\text{cofinal arithmetic QQRH slopes}\\
\iff\text{arithmetic defect spectrum reaches zero}
\iff\text{critical Herglotz shift is zero},
\end{gathered}}
\]
and, conditional on \(U_s\) and the actual analytic realization,
\[
\boxed{
\mathrm{RH}_\Lambda
\iff\text{QQRH on those arithmetic slopes}
\iff\text{the corresponding actual Riesz growth tests}.
}
\]
The finite-data comparison `Bridge_+` is a concrete next research target
for connecting the conclusions of these two chains. Its denominator
content must be proved; positivity or similarity of formulas alone does
not supply it.

## 10. Exact spectral comparison and one finite scalar extension

[ODD_ZETA_QQRH_SPECTRAL_COMPARISON.md](ODD_ZETA_QQRH_SPECTRAL_COMPARISON.md)
strengthens this attachment before assuming admission. With
\(b_\Lambda\) the largest normalized horizontal defect of an actual zero,
\[
\forall\beta\ \mathrm{QQRH}_\Lambda(m_\beta)
\iff b_\Lambda\le a_s.
\]
The same condition is an integer quadratic-cone inequality, positivity
of a matrix built from the existing rational Gram form, positivity of a
comparison operator, and a relative Herglotz condition.

The extension also proves that one finite weighted mixture of actual
Riesz coefficients recovers the growth rate of the largest sampled
wedge. Combining that mixture with the all-odd rational sequence gives
a single finite scalar limit equivalent to uniform admission together
with all-slope QQRH. It retains both inputs and establishes neither
vanishing assertion.
