# Signed atomic structure, Christoffel kernels, and exact positivity witnesses for zeta seven

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: paper derivation and static source inspection; no native proof claim.

Inspected project revision:
b99a5609705b29ed1a51ceeec735892ad420c31e.

This note proves structural consequences of the retained positive moment
realization. For fixed finite numerator and pole data, varying the arithmetic
parameter adds a signed measure supported at negative nodes. The resulting
determinants have real roots, and simultaneous positivity of all ordinary
and shifted Hankel matrices identifies the parameter uniquely as
\(\xi=\zeta(7)\).

The same argument supplies a finite rational certificate excluding any
given rational parameter when a suitable negative quadratic-form value is
found. It proves completeness of that search for parameters already known
to differ from \(\xi\). It does not prove that every rational differs from
\(\xi\), or supply the cofinal determinant-content estimate for the growing
family.

## 1. Fixed data and the retained moment identity

Fix \(h\ge1\), distinct positive integers
\(j_1<\cdots<j_h\), and \(W\in\mathbb Q[t]\). Put

\[
z_a=-j_a^2,\qquad
D(t)=\prod_{a=1}^h(t-z_a),\qquad
b_a=\frac{j_a^6W(z_a)}{D'(z_a)}.
\tag{1}
\]

Assume \(W(t)>0\) for every \(t>0\). For the uniqueness result, assume
also that at least one \(b_a\ne0\). The retained numerator

\[
W(t)=\prod_{u\in A}(t+u^2)^r,\qquad
r\text{ even},\qquad 0<u<j_1\quad(u\in A)
\tag{2}
\]

satisfies these assumptions, with every \(b_a\ne0\). Empty \(A\), giving
\(W=1\), is allowed. The empty pole set is excluded from uniqueness:
with no poles the functional has no dependence on the parameter.

Use the project's algebraic functional

\[
\mu_X(t^e)=(-1)^eB_{2e+2}
\frac{(2e+7)!}{720(2e+2)!},
\tag{3}
\]

\[
\mu_X\!\left(\frac1{t+j^2}\right)
=j^6(X-H_j^{(7)})+\frac1{2j}-\frac16,
\qquad H_j^{(7)}=\sum_{v=1}^jv^{-7}.
\tag{4}
\]

Polynomial division and simple partial fractions extend this functional
to the rational functions used below. On rational polynomial arguments,
the functional values are rational affine functions of \(X\). Extend by
real linearity when the polynomial argument has real coefficients.

The retained analytic identification is

\[
\mu_\xi(R)=\int_0^\infty R(y^2)w_7(y)\,dy,
\qquad
w_7(y)=\frac{y^7g^{(6)}(y)}{360},
\qquad
g(y)=\frac1{e^{2\pi y}-1}.
\tag{5}
\]

Equations (3)--(5) are the existing on-paper identities in
[the sparse-pole energy note][energy], Section 1. This note uses their
actual-\(\zeta(7)\) normalization. Their analytic identification remains
separate from the prepared Lean constructors.

Define a linear functional on polynomials and its moments by

\[
L_X(p)=\mu_X(Wp/D),\qquad m_s(X)=L_X(t^s).
\tag{6}
\]

Here \(W,D\), and their finite pole set remain fixed while the matrix size
below is allowed to increase. The current finite constructor has size
\(h\); the extension to arbitrary matrix size in this paper is not claimed
as an existing formalized theorem.

## 2. Positive measure and the exponential moment needed later

Let \(\nu\) be the pushforward under \(y\mapsto y^2\) of

\[
\frac{W(y^2)}{D(y^2)}w_7(y)\,dy.
\]

Then (5) gives

\[
L_\xi(p)=\int_0^\infty p(t)\,d\nu(t).
\tag{7}
\]

For \(y>0\), differentiating the locally uniformly convergent exponential
series for \(g\) gives

\[
g^{(6)}(y)=(2\pi)^6\sum_{v\ge1}v^6e^{-2\pi vy}>0.
\]

Consequently \(\nu\) has strictly positive density on \(t>0\).
In particular, for every nonzero real polynomial \(p\),

\[
L_\xi(p^2)>0,\qquad L_\xi(tp^2)>0.
\tag{8}
\]

Indeed, a nonzero polynomial has only finitely many real zeros, whereas
the density is positive on every open subinterval of \((0,\infty)\).

The same series, or the convergent Laurent expansion of \(g\) at zero,
shows that \(w_7\) is bounded near zero. For \(y\ge1\) the series gives

\[
w_7(y)=O(y^7e^{-2\pi y}).
\]

The fixed rational function \(W(y^2)/D(y^2)\) is bounded near zero and
has at most polynomial growth at infinity. Therefore all its weighted
moments exist, and

\[
\boxed{\int_0^\infty e^{s\sqrt t}\,d\nu(t)<\infty
\quad\text{for every }0<s<2\pi.}
\tag{9}
\]

This square-root exponential moment is the analytic input used in the
uniqueness proof. An exponential moment in \(t\) itself is neither asserted
nor needed.

## 3. Exact signed atomic perturbation

For any polynomial \(p\), the partial-fraction coefficient of \(Wp/D\)
at \(z_a\) is

\[
\frac{W(z_a)p(z_a)}{D'(z_a)}.
\]

The polynomial part of \(\mu_X\) is independent of \(X\), while the slope
of (4) is \(j_a^6\). Subtracting the value at \(\xi\) therefore gives

\[
\boxed{
L_X(p)=L_\xi(p)+(X-\xi)\sum_{a=1}^hb_ap(z_a).
}
\tag{10}
\]

Equivalently, on polynomial arguments,

\[
L_X=\nu+(X-\xi)\sum_{a=1}^hb_a\delta_{z_a}.
\tag{11}
\]

The expression on the right is a finite signed measure on the real line.
All added nodes are negative. It is not being asserted to be a positive
measure, or a measure supported on the positive half-line.

For every \(s\ge0\), (10) gives

\[
m_s(X)=m_s(\xi)+(X-\xi)\sum_{a=1}^hb_a(-j_a^2)^s.
\tag{12}
\]

This is an exact identity for the actual rational moments. No change of
primitive normalization or choice of free coefficients is involved.

## 4. Christoffel kernel and determinant geometry

For \(n\ge1\), use indices \(0\le i,l<n\) and define

\[
G_n(X)=(m_{i+l}(X)),\qquad
H_n=G_n(\xi),\qquad
V_n=(z_a^i)_{\substack{0\le i<n\\1\le a\le h}}.
\]

By (8), \(H_n\) is positive definite. Equation (12) gives

\[
\boxed{
G_n(X)=H_n+(X-\xi)V_n\operatorname{diag}(b_a)V_n^{\mathsf T}.
}
\tag{13}
\]

Write \(\Delta_n(X)=\det G_n(X)\), and let

\[
K_n=V_n^{\mathsf T}H_n^{-1}V_n.
\]

The matrix determinant lemma yields

\[
\boxed{
\frac{\Delta_n(X)}{\Delta_n(\xi)}
=\det\!\left(I_h+(X-\xi)\operatorname{diag}(b_a)K_n\right).
}
\tag{14}
\]

If \(\pi_0,\ldots,\pi_{n-1}\) are the orthonormal polynomials of \(\nu\),
then the Gram-matrix expression for their reproducing kernel gives

\[
(K_n)_{ab}
=\sum_{v=0}^{n-1}\pi_v(z_a)\pi_v(z_b).
\tag{15}
\]

For example, write the vector of these orthonormal polynomials as
\(T(1,t,\ldots,t^{n-1})^{\mathsf T}\). Then
\(TH_nT^{\mathsf T}=I\), hence \(T^{\mathsf T}T=H_n^{-1}\), which proves
(15) by evaluation at the nodes. In particular,

\[
K_{n+1}-K_n=
(\pi_n(z_a))_a(\pi_n(z_a))_a^{\mathsf T}\succeq0.
\tag{16}
\]

This positive rank-one increment does not itself imply monotonicity of
the signed matrix \(\operatorname{diag}(b_a)K_n\).

### Real roots

Put

\[
C_n=
H_n^{-1/2}V_n\operatorname{diag}(b_a)V_n^{\mathsf T}H_n^{-1/2}.
\]

This matrix is real symmetric. If its nonzero eigenvalues are
\(\lambda_1,\ldots,\lambda_r\), counted with multiplicity, then

\[
\frac{\Delta_n(X)}{\Delta_n(\xi)}
=\prod_{v=1}^r(1+(X-\xi)\lambda_v).
\tag{17}
\]

Every zero is consequently real and has the form
\(\xi-1/\lambda_v\). No zero equals \(\xi\), since
\(\Delta_n(\xi)>0\). No simplicity claim is made.

For \(n\ge h\), the Vandermonde matrix \(V_n\) has full column rank.
If all \(b_a\ne0\), the nonzero inertia of \(C_n\) is the inertia of
\(\operatorname{diag}(b_a)\). This follows by an invertible congruence
reducing the full-column-rank matrix \(H_n^{-1/2}V_n\) to
\(\begin{pmatrix}I_h\\0\end{pmatrix}\). Thus
\(\deg\Delta_n=h\), even when \(n>h\). If some \(b_a=0\), the same
argument on the active columns gives degree equal to their number for
\(n\ge h\).

Under (2), \(W(z_a)>0\). Because the positive integers \(j_a\) are
in increasing order, the nodes \(z_a\) are in decreasing order, and

\[
\operatorname{sign}D'(z_a)=(-1)^{a-1},
\qquad
\operatorname{sign}b_a=(-1)^{a-1}.
\tag{18}
\]

It follows that, for every \(n\ge h\),

\[
\boxed{
\begin{array}{l}
\lceil h/2\rceil\text{ zeros of }\Delta_n\text{ lie strictly below }\xi,\\
\lfloor h/2\rfloor\text{ zeros of }\Delta_n\text{ lie strictly above }\xi,
\end{array}}
\tag{19}
\]

with multiplicity. For the original size \(n=h\), this is exactly the
retained determinant, before its positive leading-magnitude normalization.
Its leading sign is \((-1)^{h(h-1)/2}\), consistently with (18).

### The ordinary positive-definite interval

Equation (13) is positive definite exactly when

\[
1+(X-\xi)\lambda_v>0\qquad(1\le v\le r).
\]

When positive eigenvalues exist, the lower endpoint is
\(\xi-1/\lambda_+\), where \(\lambda_+\) is the largest positive
eigenvalue. When negative eigenvalues exist, the upper endpoint is
\(\xi-1/\lambda_-\), where \(\lambda_-\) is the most negative
eigenvalue. The absent side has infinite endpoint.

Ordinary positivity alone does not generally identify \(\xi\).
For \(h=1\) under (2), \(b_1>0\); every \(X\ge\xi\) gives a positive
measure on the whole real line in (11), and hence positive ordinary
Hankel matrices at every size. Its extra atom lies at a negative node.
The shifted matrices below impose the required support condition.

## 5. All-orders Stieltjes positivity identifies the parameter

Define the shifted matrices

\[
G_n^{(1)}(X)=(m_{i+l+1}(X))_{0\le i,l<n}.
\tag{20}
\]

Their actual matrices \(G_n^{(1)}(\xi)\) are positive definite by (8).
Their slope matrices are
\(V_n\operatorname{diag}(z_ab_a)V_n^{\mathsf T}\).

**Theorem.** Under the fixed-data hypotheses of Section 1,

\[
\boxed{
\bigl[G_n(X)\succeq0\text{ and }G_n^{(1)}(X)\succeq0
\text{ for every }n\ge1\bigr]
\quad\Longleftrightarrow\quad X=\xi.
}
\tag{21}
\]

**Proof.** The reverse implication follows from (7)--(8). For the forward
implication, the Stieltjes moment theorem supplies a positive Borel
measure \(\sigma\) on \([0,\infty)\) whose moments are \(m_s(X)\).
The precise criterion is [Schmüdgen, Theorem 1.15][moment], printed
page 15: positivity of every ordinary and shifted Hankel matrix is
equivalent to such a representing measure. Its total mass is the finite
number \(m_0(X)\).

Let \(\delta=X-\xi\). We first prove the exponential moment of
\(\sigma\), rather than assuming it. By (12), for every \(s\ge0\),

\[
|m_s(X)|
\le m_s(\xi)+|\delta|\sum_a|b_a|j_a^{2s}.
\]

Fix \(0<u<2\pi\). Multiplying by \(u^{2s}/(2s)!\), summing, and using
(9) gives

\[
\begin{aligned}
\sum_{s\ge0}\frac{u^{2s}|m_s(X)|}{(2s)!}
&\le
\int\cosh(u\sqrt t)\,d\nu(t)
+|\delta|\sum_a|b_a|\cosh(uj_a)\\
&<\infty.
\end{aligned}
\tag{22}
\]

Since \(\sigma\) is positive and supported on \([0,\infty)\),
its moments are nonnegative. Tonelli's theorem applied to the
nonnegative series for \(\cosh\) therefore proves

\[
\int\cosh(u\sqrt t)\,d\sigma(t)
=\sum_{s\ge0}\frac{u^{2s}m_s(X)}{(2s)!}<\infty.
\]

As \(e^{u\sqrt t}\le2\cosh(u\sqrt t)\) for \(t\ge0\), we have established

\[
\int e^{u\sqrt t}\,d\sigma(t)<\infty
\qquad(0<u<2\pi).
\tag{23}
\]

Symmetrize the images of \(\sigma\) and \(\nu\) under
\(t\mapsto\sqrt t\). Denote the resulting finite positive measures
on \(\mathbb R\) by \(\rho_X\) and \(\rho_\xi\); explicitly,

\[
\int f(y)\,d\rho_X(y)
=\frac12\int[f(\sqrt t)+f(-\sqrt t)]\,d\sigma(t),
\tag{24}
\]

and similarly for \(\rho_\xi\). Their odd moments vanish, and their
moments of degree \(2s\) are respectively \(m_s(X)\) and \(m_s(\xi)\).
Both measures have finite \(\int e^{u|y|}\,d\rho(y)\) for
\(0<u<2\pi\), by (9) and (23).

For one such \(u\), the Fourier transforms

\[
\Phi_X(z)=\int e^{izy}\,d\rho_X(y),\qquad
\Phi_\xi(z)=\int e^{izy}\,d\rho_\xi(y)
\]

are holomorphic on the connected strip \(|\operatorname{Im}z|<u\).
On each smaller closed strip, an exponential bound with a slightly
larger exponent below \(u\) dominates the integrand and its derivatives;
this justifies holomorphic differentiation under the integral.

For \(|z|<u\), the exponential moment also permits termwise integration
of the entire exponential series. Substituting (12) gives

\[
\begin{aligned}
\Phi_X(z)-\Phi_\xi(z)
&=\delta\sum_a b_a
\sum_{s\ge0}\frac{(-1)^s(-j_a^2)^s z^{2s}}{(2s)!}\\
&=\delta\sum_a b_a\cosh(j_a z).
\end{aligned}
\tag{25}
\]

The two signs cancel. The resulting function is \(\cosh\), rather than
the bounded cosine function. The identity theorem extends (25) from
the disk to the whole strip, in particular to every real \(z=\tau\).

On the real axis,

\[
|\Phi_X(\tau)-\Phi_\xi(\tau)|
\le \sigma([0,\infty))+\nu([0,\infty)).
\]

Choose the largest \(j_a\) for which \(b_a\ne0\). Divide (25) by
\(e^{j_a\tau}\), and let \(\tau\to+\infty\). The bounded left side
tends to zero. On the right, the distinct smaller pole terms vanish,
while the largest term tends to \(\delta b_a/2\). Hence \(\delta=0\).
This proves (21).

If every \(b_a=0\), (10) is independent of \(X\), so the conclusion
would fail. The nonzero-perturbation assumption is therefore essential.

## 6. Nested finite intervals converge to the actual zeta value

For fixed \(W,D\), set

\[
\mathcal C_n=
\{X\in\mathbb R:
G_n(X)\succeq0,\ G_n^{(1)}(X)\succeq0\}.
\tag{26}
\]

These are nonempty closed convex intervals: the matrices are affine
in \(X\), and the cone of positive semidefinite matrices is closed and
convex. They are nested, since each size-\(n\) matrix is a principal
submatrix of its size-\((n+1)\) counterpart. Equation (8) and continuity
show that \(\xi\) lies in the interior of every finite \(\mathcal C_n\).

They are bounded once \(n\ge h\). To see this without an asymptotic
estimate, choose any \(a\) with \(b_a\ne0\) and form the rational
Lagrange polynomial

\[
\ell_a(t)=\frac{D(t)}{(t-z_a)D'(z_a)},\qquad
\ell_a(z_v)=\mathbf1_{a=v}.
\]

Its degree is \(h-1\). Both positivity conditions at size \(h\) imply

\[
L_X(\ell_a^2)=A_a+(X-\xi)b_a\ge0,
\qquad A_a=L_\xi(\ell_a^2)>0,
\]

\[
L_X(t\ell_a^2)=A_a^{(1)}+(X-\xi)z_ab_a\ge0,
\qquad A_a^{(1)}=L_\xi(t\ell_a^2)>0.
\tag{27}
\]

The two nonzero slopes have opposite signs because \(z_a<0\).
These inequalities therefore bound \(X\) on both sides. Moreover,
the endpoints of these two scalar half-lines are rational: each
functional on the left of (27) is an explicitly rational affine
function of \(X\). The appearance of \(\xi\) in the displayed
decomposition is not needed to compute those roots.

It now follows from (21) that

\[
\boxed{\bigcap_{n\ge h}\mathcal C_n=\{\xi\}.}
\tag{28}
\]

Write \(\mathcal C_n=[a_n,c_n]\) for \(n\ge h\).
They form nested compact intervals. Hence

\[
a_n\uparrow\xi,\qquad c_n\downarrow\xi,\qquad
c_n-a_n\longrightarrow0.
\tag{29}
\]

For example, monotonicity gives limits \(a_\infty\le c_\infty\);
the intersection is exactly \([a_\infty,c_\infty]\), and (28)
identifies both limits.

Each finite interval is defined by finitely many rational polynomial
inequalities: test all principal minors of the two matrices.
Testing only their leading principal minors is not a general
positive-semidefinite criterion. Thus a finite interval can in
principle be handled by exact real algebraic computations.

At either finite endpoint, at least one of the two matrices is singular;
otherwise both would be positive definite in a neighborhood of the
endpoint. Consequently each endpoint is a zero of
\(\det G_n(X)\) or \(\det G_n^{(1)}(X)\), both nonzero rational
polynomials. Their degrees are at most \(h\), by the finite-rank
perturbation. Under (2), for \(n\ge h\) both degrees equal \(h\).
Thus (29) supplies algebraic enclosures of bounded degree for each
fixed pole family. No bound on their coefficient heights or on the
rate of (29) has been proved here.

## 7. A finite rational seed certificate

Fix rational \(q\), a nonzero \(p\in\mathbb Q[t]\), and
\(\varepsilon\in\{0,1\}\). A certificate is the exact rational inequality

\[
\boxed{
\mu_q\!\left(\frac{W(t)t^\varepsilon p(t)^2}{D(t)}\right)\le0.
}
\tag{30}
\]

Every quantity on the left is computable by finite polynomial division,
partial fractions, rational Bernoulli numbers, and finite rational
harmonic sums. If \(q=\xi\), (8) makes the same quantity strictly
positive. Therefore a valid certificate proves \(q\ne\xi\).
The requirement \(p\ne0\) matters for this non-strict version.

There is a converse with a strict negative witness:

\[
\boxed{
q\in\mathbb Q,\ q\ne\xi
\quad\Longrightarrow\quad
\exists\,0\ne p\in\mathbb Z[t],\quad
\exists\,\varepsilon\in\{0,1\},\quad
\mu_q(Wt^\varepsilon p^2/D)<0.
}
\tag{31}
\]

Indeed, (21) implies that some ordinary or shifted matrix at \(q\)
is not positive semidefinite. There is a real coefficient vector
with strictly negative quadratic-form value. The matrix entries
are rational, and the quadratic form is continuous, so a sufficiently
close rational vector still has strictly negative value. Multiplying
that vector by a positive common denominator produces an integer
polynomial; its quadratic-form value is multiplied by a positive
square and remains negative.

Enumerating integer polynomials and the two values of \(\varepsilon\)
therefore eventually finds a certificate for every unequal rational
seed. This statement contains the premise \(q\ne\xi\). It does not
establish that premise for every rational seed, and supplies no
uniform terminating search bound. If \(\xi\) were rational, its own
seed would satisfy all the positivity tests and would never produce
an exclusion certificate.

### Symbolic example

Take \(W=1\), \(D=t+4\), \(q=1\), \(p=1\), and \(\varepsilon=0\).
Equation (4), with \(j=2\), gives

\[
\mu_q\!\left(\frac1{t+4}\right)
=64\left(q-\frac{129}{128}\right)+\frac1{12}.
\]

At \(q=1\) this equals

\[
-\frac12+\frac1{12}=-\frac5{12}<0.
\]

This is an exact certificate for \(\zeta(7)\ne1\). It is a symbolic
evaluation of the retained rational formula, without a numerical
approximation to zeta.

### The two constant tests give an explicit enclosure

For \(W=1\), \(D=t+j^2\), and any integer \(j\ge1\), use \(p=1\).
The ordinary test gives \(\mu_\xi((t+j^2)^{-1})>0\).
Since (3) gives \(\mu_\xi(1)=7/12\), the shifted test gives

\[
0<\mu_\xi\!\left(\frac{t}{t+j^2}\right)
=\frac7{12}-j^2\mu_\xi\!\left(\frac1{t+j^2}\right).
\]

Substituting (4) proves the rational enclosure

\[
\boxed{
H_j^{(7)}+\frac1{6j^6}-\frac1{2j^7}
<\xi<
H_j^{(7)}+\frac1{6j^6}-\frac1{2j^7}
+\frac7{12j^8}.
}
\tag{32}
\]

Its width is exactly \(7/(12j^8)\). This illustrates a concrete
finite use of the positivity interface without treating convergence
of rational bounds as an irrationality proof.

## 8. Scope for the retained growing determinant and probability structure

At each original index \(K\), taking \(W=W_K\), \(D=D_K\), and
\(n=h_K\) recovers the actual determinant. Equations (13)--(19) apply
to that determinant without changing its coefficient denominator,
Gauss content, or primitive integer normalization.

In (21) and (29), however, \(W,D\) are fixed while \(n\to\infty\).
These results do not give a uniform estimate along the different
sequence \(W_K,D_K,n=h_K\). They provide neither a rate for shrinking
enclosures along that sequence nor a height estimate for its
determinant polynomials.

The positive measure \(\nu\), after division by its positive total
mass, is an actual probability law with the exponential moment (9).
The theorem also shows that a candidate all-orders moment law on
\([0,\infty)\) for the same affine moments can occur only at
\(X=\xi\). Identifying a separately specified project probability
structure with these particular moments would require a proof of
that identification. Probability normalization alone supplies no
determinant-content saving.

In particular, this note does not prove the retained cofinal
small-prime inequality

\[
L_{\mathrm{small}}(K)^2\le2^{K^2},
\]

nor the sufficient asymptotic content margin recorded in
*CONTENT_RECOVERY_RATE.md*. A uniform arithmetic bound on the actual
primitive coefficients remains separate. The new conclusions are
the signed atomic identity, real-root geometry, all-orders
Stieltjes identification, convergent finite positivity intervals
for fixed data, and the exact pointwise exclusion interface.

## Sources and evidence boundary

The moment identities and retained selector are from
[AHVRPNT_ZETA7_SPARSE_POLE_DENSE_ENERGY.txt][energy], Section 1, and
[ZETA7_PADIC_HARMONIC_BLOCK_SEPARATION.txt][harmonic], Section 1, at
the inspected revision. These are project paper derivations.

The finite partial-fraction and normalization constructions are
also recorded in the accompanying
*MOMENT_POLYNOMIAL_CONSTRUCTION.md*. Its existing matrix-size-\(h\)
constructor is distinct from the arbitrary-\(n\) analysis in this
note.

The external moment-representation input is
[Konrad Schmüdgen, *Ten Lectures on the Moment Problem*,
Theorem 1.15, printed page 15][moment].
The exponential-moment transfer, Fourier/cosh contradiction, and
their consequences above are proved explicitly in this note.

No Lean, Lake, kernel audit, numerical experiment, native compiler
result, or final theorem certification is claimed by this document.

[energy]: https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/AHVRPNT_ZETA7_SPARSE_POLE_DENSE_ENERGY.txt
[harmonic]: https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_PADIC_HARMONIC_BLOCK_SEPARATION.txt
[moment]: https://arxiv.org/pdf/2008.12698
