# Exact one-pole widths, rational witnesses, and a probability law for certificate depth

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: paper derivation; no native verification or numerical experiment.

This note specializes the fixed-family results of
*SIGNED_ATOMIC_POSITIVITY.md* to \(W=1\), \(D=t+j^2\).
It gives exact formulas for the two rational endpoints, their width,
their strict successive improvements, and explicit witness polynomials.
The width is a quotient of determinants of the base rational Bernoulli
moments: it does not require evaluating \(\zeta(7)\).

A second consequence is a probability law on certificate depths with
positive rational masses and an exact rational inverse-CDF interface.
The final section isolates a sufficient arithmetic condition for
irrationality in the reduced endpoint denominators and their cross
determinant. No growth of that arithmetic ratio is claimed.

## 1. Base moments and the one-pole parameter

Let \(\mu\) be the positive measure on \([0,\infty)\) obtained by
pushing forward \(w_7(y)\,dy\) under \(y\mapsto y^2\), using the
retained weight and analytic identity in [the project energy note][energy].
Its moments are

\[
M_k=\int t^k\,d\mu(t)
=(-1)^kB_{2k+2}\frac{(2k+7)!}{720(2k+2)!}\in\mathbb Q,
\qquad M_0=\frac7{12}.
\tag{1}
\]

The measure has positive density on \(t>0\), all moments, and
\(\int e^{u\sqrt t}\,d\mu(t)<\infty\) for \(0<u<2\pi\).
Its ordinary and shifted finite moment matrices, and those of the
positive weighted base measures below, are consequently positive
definite.

Fix an integer \(j\ge1\), and set

\[
s=j^2,\qquad z=-s,\qquad
C_j=H_j^{(7)}+\frac1{6j^6}-\frac1{2j^7},\qquad \xi=\zeta(7).
\]

For the one-pole functional, write

\[
L_X(p)=\mu_X\!\left(\frac{p(t)}{t+s}\right).
\]

The retained simple-pole identity is

\[
L_X(1)=j^6(X-C_j)=:S_X.
\tag{2}
\]

At the actual parameter,

\[
S:=S_\xi=\int\frac{d\mu(t)}{t+s}>0.
\tag{3}
\]

Polynomial division gives every other moment from \(S_X\) and
the rational base moments:

\[
L_X(t^k)=(-s)^kS_X+
\sum_{v=0}^{k-1}(-s)^{k-1-v}M_v.
\tag{4}
\]

The sum is empty when \(k=0\). Thus the finite matrices used here
are constructed by rational arithmetic with \(X\) as their sole
affine parameter.

## 2. Positive base determinants and Schur complements

For \(r\ge0\), define

\[
D_r=\det(M_{a+b})_{0\le a,b<r},
\qquad
E_r=\det(M_{a+b+1})_{0\le a,b<r}.
\tag{5}
\]

Put \(D_0=E_0=1\). For \(r\ge1\), both determinants are strictly
positive. Define the two positive definite matrices

\[
\mathbf A_r(s)=(M_{a+b+1}+sM_{a+b})_{a,b<r},
\]

\[
\mathbf B_r(s)=(M_{a+b+2}+sM_{a+b+1})_{a,b<r},
\tag{6}
\]

and their determinants

\[
\mathcal A_r(s)=\det\mathbf A_r(s),\qquad
\mathcal B_r(s)=\det\mathbf B_r(s),\qquad
\mathcal A_0=\mathcal B_0=1.
\]

These are Gram matrices for the positive measures
\((t+s)d\mu\) and \(t(t+s)d\mu\).

Let

\[
v_{0,r}=(M_0,\ldots,M_{r-1})^{\mathsf T},\qquad
v_{1,r}=(M_1,\ldots,M_r)^{\mathsf T}.
\]

Define rational numbers

\[
\alpha_r=v_{0,r}^{\mathsf T}\mathbf A_r^{-1}v_{0,r},
\qquad
\beta_r=\frac{M_0-v_{1,r}^{\mathsf T}\mathbf B_r^{-1}v_{1,r}}s.
\tag{7}
\]

At \(r=0\), the quadratic forms mean zero, so
\(\alpha_0=0\) and \(\beta_0=M_0/s\).

For matrix size \(n=r+1\), let

\[
G_n(X)=(L_X(t^{a+b}))_{a,b<n},\qquad
G_n^{(1)}(X)=(L_X(t^{a+b+1}))_{a,b<n}.
\]

Use the monic polynomial basis

\[
1,\quad t+s,\quad t(t+s),\quad\ldots,\quad t^{r-1}(t+s).
\tag{8}
\]

Its change-of-basis matrix is triangular with diagonal entries one.
Therefore it preserves both Gram determinants exactly. In this basis,
the ordinary matrix is

\[
\begin{pmatrix}
S_X&v_{0,r}^{\mathsf T}\\
v_{0,r}&\mathbf A_r
\end{pmatrix},
\tag{9}
\]

and the shifted matrix is

\[
\begin{pmatrix}
M_0-sS_X&v_{1,r}^{\mathsf T}\\
v_{1,r}&\mathbf B_r
\end{pmatrix}.
\tag{10}
\]

For example, the ordinary cross entry is
\(L_X((t+s)t^a)=M_a\), while its lower block is
\(L_X((t+s)^2t^{a+b})=M_{a+b+1}+sM_{a+b}\).
The shifted identities follow by inserting one extra \(t\).

Since the lower blocks are positive definite, Schur complementation
proves that the two matrices are positive semidefinite exactly when
\(\alpha_r\le S_X\le\beta_r\).

Set

\[
\ell_n=C_j+\frac{\alpha_{n-1}}{j^6},
\qquad
u_n=C_j+\frac{\beta_{n-1}}{j^6}.
\tag{11}
\]

Thus the exact joint positivity interval is

\[
\boxed{\mathcal C_n=[\ell_n,u_n].}
\tag{12}
\]

At the actual value both Gram matrices are positive definite, so
\(\ell_n<\xi<u_n\). The affine determinant identities are

\[
\boxed{
\Delta_n^-(X):=\det G_n(X)
=j^6\mathcal A_{n-1}(s)(X-\ell_n),
}
\tag{13}
\]

\[
\boxed{
\Delta_n^+(X):=\det G_n^{(1)}(X)
=j^8\mathcal B_{n-1}(s)(u_n-X).
}
\tag{14}
\]

For this one-pole pencil, the Schur-complement argument makes these
two determinant tests sufficient; no assertion about leading
principal minors of an arbitrary semidefinite matrix is being used.

## 3. Orthogonal polynomials and the exact width cancellation

Let \(P_r\) be the monic polynomial of degree \(r\) orthogonal for
\(\mu\), and let \(R_r\) be the corresponding monic polynomial for
\(t\,d\mu\). Their coefficients are rational, because their defining
linear systems have rational coefficients and positive determinants
\(D_r,E_r\). Write

\[
h_r=\int P_r(t)^2\,d\mu(t)=\frac{D_{r+1}}{D_r},
\qquad
\widetilde h_r=\int tR_r(t)^2\,d\mu(t)=\frac{E_{r+1}}{E_r}.
\tag{15}
\]

### Determinant evaluation at the negative pole

The usual bordered moment determinant for \(P_r(x)\), divided by
\(D_r\), has final row \(1,x,\ldots,x^r\). At \(x=-s\), replace its
columns, from right to left, by \(C_k+sC_{k-1}\), \(k=r,\ldots,1\).
The final row becomes \((1,0,\ldots,0)\), and expansion on that row
gives

\[
P_r(-s)=(-1)^r\frac{\mathcal A_r(s)}{D_r},
\qquad
R_r(-s)=(-1)^r\frac{\mathcal B_r(s)}{E_r}.
\tag{16}
\]

Applying the first identity at \(s=0\) also gives

\[
P_r(0)=(-1)^r\frac{E_r}{D_r}\ne0.
\tag{17}
\]

These formulas justify all divisions below. In particular,
\(P_r(-s)R_r(-s)>0\).

### Second-kind polynomials and their Wronskian

Define polynomial divided-difference integrals

\[
Q_r(x)=\int\frac{P_r(x)-P_r(t)}{x-t}\,d\mu(t),
\qquad
\widetilde Q_r(x)=
\int t\,\frac{R_r(x)-R_r(t)}{x-t}\,d\mu(t).
\tag{18}
\]

Here \(Q_0=\widetilde Q_0=0\). The quotient in the integrand is
a polynomial, including at a coincident argument.

The monic three-term recurrence for \(P_r\) has last coefficient
\(h_r/h_{r-1}\). For \(r\ge1\), \(Q_r\) obeys the same recurrence:
the additional integral term is \(\int P_r\,d\mu=0\).
Their Wronskian therefore obeys the same multiplicative recurrence,
starting with \(P_0Q_1-P_1Q_0=M_0=h_0\). Consequently

\[
\boxed{P_r(x)Q_{r+1}(x)-P_{r+1}(x)Q_r(x)=h_r.}
\tag{19}
\]

The monic Christoffel transformation at zero is

\[
tR_r(t)=P_{r+1}(t)-\kappa_rP_r(t),
\qquad
\kappa_r=\frac{P_{r+1}(0)}{P_r(0)}.
\tag{20}
\]

Indeed, its right side vanishes at zero. After division by \(t\)
it is monic of degree \(r\), and its inner product for \(t\,d\mu\)
with every polynomial of degree below \(r\) vanishes by orthogonality
of \(P_r,P_{r+1}\). This characterizes \(R_r\).

Taking divided differences in (20) gives the companion identity

\[
\widetilde Q_r(x)
=Q_{r+1}(x)-\kappa_rQ_r(x)-M_0R_r(x).
\tag{21}
\]

### Resolvent endpoints

The variational argument in Section 4, or the same orthogonality
equations used in (7), gives

\[
\alpha_r=-\frac{Q_r(z)}{P_r(z)},\qquad
\beta_r=\frac{M_0+\widetilde Q_r(z)/R_r(z)}s,
\qquad z=-s.
\tag{22}
\]

One direct check of the first formula is to write
\(P_r(t)/P_r(z)=1+(t+s)q(t)\), with \(\deg q<r\).
It minimizes the constrained quadratic form in Section 4.
Orthogonality gives
\(\int P_r(t)q(t)\,d\mu(t)=0\), so its value is
\(S+Q_r(z)/P_r(z)=S-\alpha_r\).
The same argument for \(t\,d\mu\) proves the second formula.

Put the difference in (22) over the denominator
\(sP_r(z)R_r(z)\). Its numerator is

\[
M_0P_rR_r+P_r\widetilde Q_r-zQ_rR_r.
\]

Using (20)--(21), this becomes
\(P_rQ_{r+1}-P_{r+1}Q_r=h_r\). Thus

\[
\boxed{
\beta_r-\alpha_r
=\frac{h_r}{sP_r(-s)R_r(-s)}
=\frac{D_{r+1}E_r}
{s\,\mathcal A_r(s)\mathcal B_r(s)}.
}
\tag{23}
\]

Finally, the exact zeta enclosure width is

\[
\boxed{
w_n:=u_n-\ell_n
=\frac{D_nE_{n-1}}
{j^8\,\mathcal A_{n-1}(j^2)\mathcal B_{n-1}(j^2)}
>0.
}
\tag{24}
\]

Every factor in this formula is rational and comes from base moments.
There is no zeta value in its computation.

At \(n=1\), it reduces to
\(w_1=7/(12j^8)\). At \(n=2\), the corresponding resolvent width
\(\beta_1-\alpha_1\) is

\[
\frac{M_1(M_0M_2-M_1^2)}
{s(M_1+sM_0)(M_2+sM_1)}.
\]

These are symbolic identities, not numerical evaluations.

## 4. Christoffel minima, exact errors, and explicit witnesses

For the measure \(d\nu=d\mu/(t+s)\), define

\[
K_n^\nu(z,z)=
v_n(z)^{\mathsf T}
\left(\int v_n(t)v_n(t)^{\mathsf T}\,d\nu(t)\right)^{-1}
v_n(z),
\quad
v_n(t)=(1,t,\ldots,t^{n-1})^{\mathsf T}.
\]

The constrained minimum over \(\deg p<n\), \(p(z)=1\), is

\[
\min\int p(t)^2\,d\nu(t)=\frac1{K_n^\nu(z,z)}.
\tag{25}
\]

For completeness, this follows by Cauchy--Schwarz in the positive
Gram inner product. Equality is attained by the inverse-Gram vector
normalized to have evaluation one.

With \(r=n-1\), every admissible polynomial has the form
\(p(t)=1+(t+s)q(t)\), \(\deg q<r\).
The minimum equals \(S-\alpha_r\) by (9). Its first-order
orthogonality conditions are
\(\int p(t)t^a\,d\mu(t)=0\) for \(a<r\).
Hence the unique minimizer is \(P_r(t)/P_r(z)\).
The shifted calculation has minimizer \(R_r(t)/R_r(z)\).
Therefore

\[
\boxed{
\xi-\ell_n
=\frac1{j^6K_n^\nu(z,z)}
=\frac1{j^6P_r(z)^2}
\int\frac{P_r(t)^2}{t+s}\,d\mu(t)>0,
}
\tag{26}
\]

\[
\boxed{
u_n-\xi
=\frac1{j^8K_n^{t\nu}(z,z)}
=\frac1{j^8R_r(z)^2}
\int\frac{tR_r(t)^2}{t+s}\,d\mu(t)>0.
}
\tag{27}
\]

For example, using \(1/(t+s)\le1/s\) gives the explicit rational
upper bounds

\[
\xi-\ell_n\le\frac{h_r}{j^8P_r(-j^2)^2},
\qquad
u_n-\xi\le
\frac{\widetilde h_r}{j^{10}R_r(-j^2)^2}.
\tag{28}
\]

Equation (24) also bounds each positive error by the exact rational
width. No asymptotic estimate for these quantities is inferred here.

The signed atomic identity supplies explicit finite witnesses at
any rational candidate \(q\):

\[
\boxed{
\mu_q\!\left(\frac{P_r(t)^2}{t+j^2}\right)
=j^6P_r(-j^2)^2(q-\ell_n),
}
\tag{29}
\]

\[
\boxed{
\mu_q\!\left(\frac{tR_r(t)^2}{t+j^2}\right)
=j^8R_r(-j^2)^2(u_n-q).
}
\tag{30}
\]

Thus \(q\le\ell_n\) or \(q\ge u_n\) produces a nonpositive exact
rational certificate. At the actual zeta value the same expression
is strictly positive. These witness polynomials are constructed
from the base rational moment matrices; no search over polynomial
coefficients is necessary. Multiplying a witness by a positive
common denominator makes it an integer polynomial and preserves
the sign of its quadratic value.

## 5. Exact successive improvements

Equation (19) and the sign information in (16) give

\[
\alpha_{r+1}-\alpha_r
=-\frac{h_r}{P_{r+1}(-s)P_r(-s)}
=\frac{D_{r+1}^2}{\mathcal A_r(s)\mathcal A_{r+1}(s)}>0.
\tag{31}
\]

Apply the same identity to \(t\,d\mu\) to obtain

\[
\beta_r-\beta_{r+1}
=\frac{E_{r+1}^2}
{s\,\mathcal B_r(s)\mathcal B_{r+1}(s)}>0.
\tag{32}
\]

In terms of the zeta endpoints, this is

\[
\boxed{
\ell_{n+1}-\ell_n
=\frac{D_n^2}
{j^6\,\mathcal A_{n-1}(s)\mathcal A_n(s)}>0,
}
\tag{33}
\]

\[
\boxed{
u_n-u_{n+1}
=\frac{E_n^2}
{j^8\,\mathcal B_{n-1}(s)\mathcal B_n(s)}>0.
}
\tag{34}
\]

Their sum gives an exact rational width loss:

\[
\boxed{
w_n-w_{n+1}
=\frac{D_n^2}{j^6\mathcal A_{n-1}\mathcal A_n}
+\frac{E_n^2}{j^8\mathcal B_{n-1}\mathcal B_n}>0.
}
\tag{35}
\]

The fixed-family Stieltjes uniqueness theorem in
*SIGNED_ATOMIC_POSITIVITY.md* applies to this one-pole family and
proves

\[
\ell_n\uparrow\xi,\qquad u_n\downarrow\xi,\qquad w_n\downarrow0.
\tag{36}
\]

Equations (24), (33)--(35) add explicit finite values and increments
to that qualitative conclusion. They do not assert a growth rate
for the relevant determinants.

## 6. A rational probability law and exact seed interface

Define a probability mass on the positive integers by

\[
\boxed{\pi_n=\frac{w_n-w_{n+1}}{w_1}>0.}
\tag{37}
\]

Every mass is rational. Telescoping and (36) give

\[
\sum_{n\ge1}\pi_n=1,\qquad
\mathbb P(N\ge n)=\frac{w_n}{w_1},
\qquad
F_n:=\mathbb P(N\le n)=1-\frac{w_{n+1}}{w_1}.
\tag{38}
\]

Set \(F_0=0\). The cumulative values are rational, strictly
increasing, and tend to one.

### Rational input

For an exact rational seed \(u\) with \(0\le u<1\), return the least
integer \(n\ge1\) satisfying

\[
F_n\ge u.
\tag{39}
\]

This search terminates because \(F_n\to1\), and each comparison is
rational. With the convention \(n\ge1\), the input \(u=0\) returns
one. More explicitly, every desired depth \(n\) has a rational seed:
\((F_{n-1}+F_n)/2\) selects it.

**Corollary: cofinal depths from rational seeds approaching one.**
Write \(N(u)\) for the selection rule (39). For \(k\ge1\), set

\[
u_k^{\mathrm{seed}}=1-2^{-k},\qquad
m_k=N(u_k^{\mathrm{seed}})+1.
\]

Then \(F_{N(u_k^{\mathrm{seed}})}\ge u_k^{\mathrm{seed}}\) and
(38) give the exact rational bound

\[
\boxed{w_{m_k}\le2^{-k}w_1.}
\]

The sequence \(m_k\) is nondecreasing because \(u_k^{\mathrm{seed}}\)
increases.
It is unbounded: if \(m_k\le M\) for every \(k\), then
\(0<w_M\le w_{m_k}\le2^{-k}w_1\) for every \(k\), a contradiction.
Thus these seeds construct a cofinal sequence of rational enclosure
width certificates. Each search terminates using finite rational
comparisons, without a numerical zeta oracle. The \(+1\) in \(m_k\)
is required by the definition \(F_n=1-w_{n+1}/w_1\).
This gives no bound on \(m_k\) as a function of \(k\), or on the
reduced endpoint heights, and does not prove the denominator-ratio
condition in Section 7.

### Paired pointwise witnesses from a single rational input

Fix \(j\) once. A rational \(\rho\in[0,1)\) can be the sole variable
input: set \(m=N(\rho)+1\). By (38)--(39),

\[
\boxed{w_m\le(1-\rho)w_1=(1-\rho)\frac7{12j^8}.}
\]

Return the two rational target and polynomial witness packets

\[
\boxed{
\mathsf C^-_\rho=(\ell_m,0,P_{m-1}),\qquad
\mathsf C^+_\rho=(u_m,1,R_{m-1}).
}
\]

The middle coordinate is the shift exponent. Equations (29)--(30)
give the exact identities

\[
L_{\ell_m}(P_{m-1}^2)=0,\qquad
L_{u_m}(tR_{m-1}^2)=0.
\]

Each packet is therefore a nonpositive rational sign certificate
with reduced numerator zero and a nonzero monic test polynomial.
Clearing the polynomial coefficients gives an integer-polynomial
packet with the same zero value. Strict positivity at the actual
parameter proves \(\ell_m\ne\xi\) and \(u_m\ne\xi\). All packet
data come from finite rational moment arithmetic, without a numerical
value of \(\xi\). Seeds \(1-2^{-k}\) produce cofinal depths and
both targets approach \(\xi\) within the stated width bound.

These are witnesses for the two rational targets selected by the
seed. They do not establish termination for every prescribed rational
target or irrationality of \(\xi\).

For rational input the depth selector \(N\) is deterministic. If
instead the input is a continuously uniform random variable on
\([0,1)\), the selector \(N\) has exactly the law (37); its
intervals of selection have lengths
\(F_n-F_{n-1}=\pi_n\). The convention at their endpoints does not
change that law. The packet depth \(m=N+1\) has the correspondingly
shifted law.

Given a candidate rational \(q\), the selected depth produces
\(\ell_n,u_n,P_{n-1},R_{n-1}\). Equations (29)--(30) certify
exclusion if \(q\) is outside the open interval
\((\ell_n,u_n)\). Otherwise that particular seed is inconclusive.

### Pointwise certificate extraction by two integer comparisons

Write \(q=A/B\), \(B>0\), and the endpoints as
\(\ell_n=a/b<u_n=c/d\), with \(b,d>0\). Put

\[
h_n^-=Ab-aB,\qquad h_n^+=cB-Ad.
\]

The witness values in (29)--(30) have exactly the signs of
\(h_n^-\) and \(h_n^+\), respectively. Thus the exact pointwise
decision at this depth is

\[
\boxed{h_n^-\le0\quad\text{or}\quad h_n^+\le0.}
\]

The first condition selects \(P_{n-1}\); the second selects
\(R_{n-1}\) with the extra factor \(t\). Equality at an endpoint
is a valid nonpositive certificate, because the actual parameter has
strictly positive quadratic values. If both integers are positive,
this depth is inconclusive.

Looping over all depths, or over the cofinal dyadic depths \(m_k\),
therefore halts exactly when \(q\ne\xi\). Indeed, if \(q\ne\xi\),
any depth with \(w_n\le|q-\xi|\) excludes \(q\), since both it and
\(\xi\) could not then lie strictly inside an interval of width
\(w_n\). Conversely, \(q=\xi\) remains strictly inside every
interval and never yields a certificate. Consequently, a proof of
termination on every rational input is itself equivalent to
irrationality of \(\xi\); no such all-input termination proof is
supplied by the seed construction.

### What probability establishes for an unequal candidate

If \(q\ne\xi\), convergence in (36) gives a finite \(n_q\) such that
every \(n\ge n_q\) excludes \(q\). Under (37), the probability of
selecting one of those depths is at least

\[
\frac{w_{n_q}}{w_1}>0.
\tag{40}
\]

Choosing the least successful depth makes (40) an equality, because
the intervals are nested. Repeated independent samples then find a
certificate almost surely for that fixed unequal candidate.

This assertion retains its premise \(q\ne\xi\). A proof that every
rational candidate is unequal is not supplied by the probability law.
The law and its rational seed interface are explicitly constructed
from these determinants; identifying them with any separately named
project measure requires a separate identification.

## 7. A finite denominator bound from the endpoint cross determinant

At any fixed depth, write the rational endpoints in lowest terms as

\[
\ell_n=\frac ab<\frac cd=u_n,\qquad b,d>0,
\qquad T=bc-ad\in\mathbb Z_{>0}.
\tag{41}
\]

If a rational \(A/B\), \(B>0\), lies strictly between the endpoints,
then

\[
Ab-aB\ge1,\qquad cB-Ad\ge1.
\]

Multiplying the first inequality by \(d\), the second by \(b\),
and adding gives

\[
\boxed{BT=d(Ab-aB)+b(cB-Ad)\ge b+d.}
\tag{42}
\]

The actual \(\xi\) lies strictly inside every interval. Thus each
depth unconditionally excludes all positive rational denominators
at most

\[
\boxed{
B_{\mathrm{cert}}(n)
=\left\lfloor\frac{b+d-1}{T}\right\rfloor.
}
\tag{43}
\]

Equivalently, for any supplied positive integer cutoff \(H\), the
finite inequality

\[
\boxed{HT<b+d}
\]

excludes every denominator \(1\le B\le H\). In terms of the exact
width, the same condition is

\[
\boxed{w_n\,\frac{bd}{b+d}<\frac1H.}
\]

For \(T=1\), this recovers the usual Farey-neighbor bound \(b+d-1\).
The exact relation to width is

\[
T=w_nbd,\qquad
\boxed{\frac{b+d}{T}=\frac{1/b+1/d}{w_n}.}
\tag{44}
\]

Consequently, unboundedness of \((b+d)/T\) along these exact reduced
endpoints would suffice to prove irrationality: any fixed denominator
\(B\) for \(\xi\) would bound that ratio from above by (42).
This is a sufficient arithmetic condition, not a proved growth
statement or an asserted equivalence.

Failure of \(HT<b+d\) is also not a failure of the pointwise
certificate stream. The shortcut is only sufficient, even for
excluding every denominator up to \(H\). For example,
\((1/5,3/5)\) contains no integer, but with \(H=1\) its endpoints
give \(T=10=b+d\), so the strict shortcut does not apply. The two
integer comparisons in Section 6 still decide each supplied rational
candidate exactly at the chosen depth.

Width convergence alone does not control (44). For example, the
intervals with endpoints \((n-1)/n\) and \((n+1)/n\), \(n\ge2\),
have widths \(2/n\to0\), but \(T=2n\) and
\((b+d)/T=1\). The rational number one remains strictly inside all
of them.

## 8. Exact resultant and coefficient-content formulation

There is an additional cancellation in the two actual affine
determinants (13)--(14). Using (24) gives the polynomial identity

\[
\boxed{
s\,\mathcal B_{n-1}(s)\Delta_n^-(X)
+\mathcal A_{n-1}(s)\Delta_n^+(X)
=D_nE_{n-1}.
}
\tag{45}
\]

The \(X\) terms cancel. With the conventional resultant of
\(aX+b\) and \(cX+d\) equal to \(ad-bc\), it follows that

\[
\boxed{
\operatorname{Res}(\Delta_n^-,\Delta_n^+)
=j^6D_nE_{n-1}>0.
}
\tag{46}
\]

Indeed, the product of their positive slope magnitudes times their
root separation is
\(j^{14}\mathcal A_{n-1}\mathcal B_{n-1}w_n\), which is the right
side of (46).

To expose the exact arithmetic, choose any positive integer \(L\)
clearing the coefficients of both affine polynomials. Let
\(g_-,g_+>0\) be the positive gcds of the coefficients of
\(L\Delta_n^-\) and \(L\Delta_n^+\), respectively. Their primitive
integer normalizations are

\[
\frac{L\Delta_n^-}{g_-}=bX-a,\qquad
\frac{L\Delta_n^+}{g_+}=c-dX,
\tag{47}
\]

where \(a/b,c/d\) are precisely the reduced endpoints in (41).
The signs in (13)--(14) give \(b,d>0\).

Equations (13)--(14) and (46) now give

\[
b=\frac{Lj^6\mathcal A_{n-1}}{g_-},
\qquad
d=\frac{Lj^8\mathcal B_{n-1}}{g_+},
\]

\[
\boxed{
T=\frac{L^2j^6D_nE_{n-1}}{g_-g_+}\in\mathbb Z_{>0}.
}
\tag{48}
\]

In particular, the sufficient denominator-growth ratio becomes

\[
\boxed{
\frac{b+d}{T}
=\frac{g_+\mathcal A_{n-1}(j^2)
+j^2g_-\mathcal B_{n-1}(j^2)}
{L D_nE_{n-1}}.
}
\tag{49}
\]

Replacing \(L\) by a positive integer multiple multiplies both
contents by that same integer, so (48)--(49) are independent of
artificial denominator clearing.

This reduces the proposed fixed-pole arithmetic route to the exact
contents and resultant of two rational affine determinant polynomials.
The cancellation in (46) is established; the growth required in (49)
is not. These one-pole identities also do not imply the separate
small-prime budget for the original family with a growing pole set.

## Sources and evidence boundary

The actual moment and pole identities are retained from
[AHVRPNT_ZETA7_SPARSE_POLE_DENSE_ENERGY.txt][energy], Section 1, at
the inspected project revision
b99a5609705b29ed1a51ceeec735892ad420c31e.

The fixed-family uniqueness and shrinking-interval theorem used in
(36) is proved in the accompanying *SIGNED_ATOMIC_POSITIVITY.md*.
That proof uses the Stieltjes criterion in
[Schmüdgen, *Ten Lectures on the Moment Problem*,
Theorem 1.15][moment], with its candidate-measure exponential moment
proved explicitly.

The Schur complements, Wronskian cancellation, endpoint increments,
seed law, denominator bound, and primitive resultant formulas are
derived above for the actual rational moments. No numerical growth,
Lean theorem, native pass, or final irrationality certification is
asserted.

[energy]: https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/AHVRPNT_ZETA7_SPARSE_POLE_DENSE_ENERGY.txt
[moment]: https://arxiv.org/pdf/2008.12698
