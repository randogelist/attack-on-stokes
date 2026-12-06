# Zeta(3): the global orthogonal-polynomial and Christoffel spine

## Status, scope, and proof boundaries

This note gives all-order structural and asymptotic results for the
actual reciprocal-cube annihilator family. It contains no new finite
certificate search and no numerical zeta computation.

The existing project supplies rational annihilators, positive moment
matrices, exact quadratic completion, and the strict beta enclosure.
Those existing sources have native work-check evidence recorded by the
parent workflow. The new global identifications and asymptotic chain
below are **paper-derived**, not newly admitted Lean theorems.

Native coverage update: the quantitative normalized-error edge and the
limit n^4*(zeta(3)-r_n)->1 now have dual native evidence at
`29a745fa6e566500739f54168bb78cd4c0466b29`; see
`ZETA3_ASYMPTOTIC_BRIDGES_DUAL_NATIVE_PASS.json`. The finite inverse-matrix
identity is separately admitted in the edge receipt. The measure-level
identifications, exterior estimates, determinant scales, and height
consequences below remain paper-derived unless explicitly listed in
that native evidence.

The finite inverse-kernel specialization and the normalized growth K_n/n^4->1,
as well as the dyadic block limit 15/16, subsequently passed on both workers at
`45c96ad6c69c979a10499d48ab19f73d9d4e2f7a`; see
`ZETA3_STRUCTURAL_ASYMPTOTIC_DUAL_NATIVE_PASS.json`. The more general
measure-level and Hankel/exterior assertions retain their paper-only scope.

One optional endpoint profile is explicitly identified as an application
of a sourced theorem. No full higher-order expansion, irrationality
claim, or reduced-denominator theorem is asserted.

The intended architecture has independent edges before bridges:

| Component | Independent content | Does not assume |
|---|---|---|
| Algebraic/orthogonality edge | Finite moment orthogonality, unique extremizer, reproducing kernel, recurrence, Padé readout | Asymptotic rates or arithmetic cofinality |
| Analytic edge | Generic polynomial norm bounds, monic norm scale, endpoint and exterior Christoffel estimates | The selected rational roots or their integer denominators |
| Identification bridge | The actual determinant errors equal the two Christoffel minima | A desired error bound as a premise |
| Global-height bridge | Analytic monic-value limits plus independent leading-coefficient divisibility | Reduced-denominator cancellation estimates |

No new built-bridge signal is claimed in this paper note.

## 1. Three related measures

On (0,1), define

\[
d\nu(t)=\frac{\log^2t}{2}\,dt,\qquad
d\mu(t)=\frac{d\nu(t)}{1-t},\qquad
d\sigma(t)=\frac{d\nu(t)}{1+t}.
\]

All three measures are finite and positive on every open subinterval.
Their polynomial moment functionals are denoted L_nu, L_mu, L_sigma.
In particular,

\[
L_\nu(t^k)=\frac1{(k+1)^3},\quad
\mu([0,1])=\zeta(3),\quad
\sigma([0,1])=\eta(3)=\frac34\zeta(3).
\tag{1.1}
\]

The elementary inequalities -log t>=1-t and 1+t<=2 imply

\[
d\nu\ge\tfrac12(1-t)^2dt,\qquad
d\mu\ge\tfrac12(1-t)^2dt,\qquad
d\sigma\ge\tfrac14(1-t)^2dt.
\tag{1.2}
\]

Let pi_n be the monic degree-n orthogonal polynomial for nu and let

\[
h_n^\nu=L_\nu(\pi_n^2)>0.
\]

The existing normalized annihilator polynomial is exactly

\[
p_n(t)=\frac{\pi_n(t)}{\pi_n(1)}.
\tag{1.3}
\]

Indeed, its moment equations give orthogonality to every polynomial of
degree below n. Its degree is exactly n, by positivity. Uniqueness of
the monic orthogonal polynomial then proves (1.3).

All n zeros of pi_n are simple and lie in (0,1). A self-contained proof
uses the product of its interior sign-changing roots as a test
polynomial: fewer than n such roots would produce a lower-degree
polynomial q with pi_n*q of fixed nonzero sign, contradicting
orthogonality. Consequently pi_n(1)>0 and pi_n(-1) is nonzero.

## 2. Finite recurrence, determinants, and exact increments

The usual projection argument is entirely finite and gives, for n>=1,

\[
\pi_{n+1}(t)=(t-\alpha_n)\pi_n(t)-\beta_n\pi_{n-1}(t),
\]
\[
\alpha_n=\frac{L_\nu(t\pi_n^2)}{h_n^\nu}\in(0,1),\qquad
\beta_n=\frac{h_n^\nu}{h_{n-1}^\nu}>0.
\tag{2.1}
\]

The initial polynomials are pi_0=1 and pi_1=t-1/8; no pi_(-1) or beta_0
convention is used.

The coefficients are rational, because all input moments are rational.
No claim that these recurrence coefficients are polynomial or rational
functions of n is made.

Define the cube Hankel determinant and the difference determinant by

\[
\Delta_n=\det[(i+j+1)^{-3}]_{0\le i,j<n},\quad \Delta_0=1,
\]
\[
S_n=\det[(i+j+1)^{-3}-(i+j+2)^{-3}]_{0\le i,j<n},\quad S_0=1.
\]

Triangular change from monomials to monic orthogonal polynomials gives

\[
\boxed{
\Delta_n=\prod_{j=0}^{n-1}h_j^\nu,\qquad
h_n^\nu=\frac{\Delta_{n+1}}{\Delta_n}.
}
\tag{2.2}
\]

The finite determinant evaluation identity gives

\[
\boxed{\pi_n(1)=S_n/\Delta_n.}
\tag{2.3}
\]

Here is a complete finite proof. Put m_k=(k+1)^(-3) and form the
(n+1)-by-(n+1) polynomial matrix

\[
B_n(t)=
\begin{pmatrix}
m_0&m_1&\cdots&m_n\\
m_1&m_2&\cdots&m_{n+1}\\
\vdots&\vdots&&\vdots\\
m_{n-1}&m_n&\cdots&m_{2n-1}\\
1&t&\cdots&t^n
\end{pmatrix}.
\]

Expansion along the last row gives leading coefficient Delta_n.
Applying L_nu(t^k times the determinant), for k<n, replaces its last
row by an existing moment row and gives zero. Consequently
det(B_n(t))/Delta_n is exactly the monic orthogonal polynomial pi_n.
At t=1, replace each of the first n columns by column j minus column
j+1, leaving the last column fixed. This column transformation has
determinant 1. Its last row is (0,...,0,1), and its upper-left block is
the difference matrix defining S_n. Expansion along that row gives
det B_n(1)=S_n, proving (2.3). The empty case n=0 gives 1=1.

For the original rational roots r_n, the finite second-kind Wronskian
identity gives

\[
\boxed{
r_{n+1}-r_n
=\frac{h_n^\nu}{\pi_{n+1}(1)\pi_n(1)}
=\frac{\Delta_{n+1}^2}{S_{n+1}S_n}>0.
}
\tag{2.4}
\]

An equivalent positive quadratic-form identity, requiring no Wronskian
notation, is

\[
r_{n+1}-r_n
=L_\nu\!\left((1-t)
\left(\frac{p_n(t)-p_{n+1}(t)}{1-t}\right)^2\right).
\tag{2.5}
\]

These are exact all-order identities, not asymptotic assertions.
For a complete finite rational-matrix proof of (2.4), including all
Schur-complement signs and the n=0 case, see the companion
[determinant quotient and increment edge](ZETA3_DETERMINANT_INCREMENT_EDGE_SEAM.md),
sections 2–4. That argument proves r_n=b_n^T G_n^(-1)b_n,
the bordered identity det([[G_n,b_n],[g^T,beta]])=Delta_(n+1),
and then the positive Schur update
Delta_(n+1)^2/(S_n S_(n+1)). The middle expression in (2.4) follows
from (2.2)–(2.3). These finite paper proofs are not asserted to be new
native-admitted declarations.

## 3. Christoffel minima: the meaningful identification bridge

For a finite positive measure tau, define the degree-at-most-n
Christoffel minimum by

\[
\Lambda_n(\tau,x)
=\min_{\deg q\le n,\ q(x)=1}\int q(t)^2\,d\tau(t).
\tag{3.1}
\]

This convention uses degree <=n. If phi_0,...,phi_n are orthonormal for
tau, write

\[
K_n^\tau(t,x)=\sum_{j=0}^{n}\phi_j(t)\phi_j(x).
\]

Finite orthonormal expansion and Cauchy-Schwarz prove

\[
\boxed{
\Lambda_n(\tau,x)=\frac1{K_n^\tau(x,x)},\qquad
q_{\min}(t)=\frac{K_n^\tau(t,x)}{K_n^\tau(x,x)}.
}
\tag{3.2}
\]

Equivalently, for the monomial Gram matrix M and evaluation vector
v(x)=(1,x,...,x^n),

\[
K_n^\tau(x,x)=v(x)^T M^{-1}v(x).
\]

### The endpoint 1

If q(1)=1 and deg q<=n, then q-p_n=(1-t)v with deg v<n. Thus

\[
\int p_n(q-p_n)\,d\mu=L_\nu(p_nv)=0.
\]

Completion gives

\[
\int q^2\,d\mu
=\int p_n^2\,d\mu+\int(q-p_n)^2\,d\mu.
\]

The actual moment-kernel identity from the project gives the minimum
value. Hence

\[
\boxed{
E_n:=\zeta(3)-r_n
=\Lambda_n(\mu,1)
=\frac1{K_n^\mu(1,1)},\qquad
p_n(t)=\frac{K_n^\mu(t,1)}{K_n^\mu(1,1)}.
}
\tag{3.3}
\]

Thus p_n is simultaneously an ordinary orthogonal polynomial for nu
and a normalized reproducing-kernel polynomial for mu. The change of
measure dnu=(1-t)dmu explains the relationship.

### The exterior point -1

Let f_n=p_n/p_n(-1). If q(-1)=1, then q-f_n=(1+t)v with deg v<n, and

\[
\int f_n(q-f_n)\,d\sigma=0.
\]

For the reflected rational approximants r-tilde_n defined in the
companion negative-evaluation note, the exact error identity gives

\[
\boxed{
\widetilde E_n:=\zeta(3)-\widetilde r_n
=\frac43\Lambda_n(\sigma,-1),\qquad
f_n(t)=\frac{K_n^\sigma(t,-1)}{K_n^\sigma(-1,-1)}.
}
\tag{3.4}
\]

These two identities are the bridges connecting generic analytic
extremal estimates to the specific rational families. They are proved
from orthogonality and completion; they do not assume the desired rates.

## 4. Endpoint asymptotics already forced by the exact enclosure

The existing strict beta enclosure is

\[
\frac1{(n+1)^2(n+2)^2}<E_n<
\frac1{n^2(n+1)^2}\qquad(n\ge1).
\]

It directly proves

\[
\boxed{n^4E_n\longrightarrow1,\qquad
E_n=n^{-4}+O(n^{-5}),\qquad K_n^\mu(1,1)\sim n^4.}
\tag{4.1}
\]

More precisely,

\[
-6\le\liminf n(n^4E_n-1)
\le\limsup n(n^4E_n-1)\le-2.
\tag{4.2}
\]

The inequalities do not prove that this correction has a limit.

One must not differentiate E_n~n^-4 to assert a pointwise asymptotic
for consecutive differences. What follows immediately is:

- r_(n+1)-r_n>0;
- r_(n+1)-r_n <= (8+o(1))n^-5;
- for every fixed tau>1,

\[
\boxed{
n^4(r_{\lfloor\tau n\rfloor}-r_n)\longrightarrow1-\tau^{-4}.
}
\tag{4.3}
\]

In particular, the dyadic block increment has limit 15/16 after
multiplication by n^4. A pointwise statement
n^5(r_(n+1)-r_n)->4 requires additional regularity and is not proved here.

## 5. A generic polynomial analytic edge

The exterior root rate can be proved without importing a strong
orthogonal-polynomial asymptotic theorem.

Let u be a polynomial of degree at most n>=1 and
S=max_[0,1]|u|. Expand u((x+1)/2) in Chebyshev polynomials:

\[
u((x+1)/2)=\sum_{k=0}^n a_kT_k(x).
\]

Cosine orthogonality gives |a_0|<=S and |a_k|<=2S for k>=1.
The elementary trigonometric formula for T_k' gives
max_[-1,1]|T_k'|<=k^2. Consequently,

\[
\max_{[0,1]}|u'|
\le4S\sum_{k=1}^n k^2
\le4n^3S.
\tag{5.1}
\]

At a point where |u|=S, choose a one-sided interval of length
delta=1/(8n^3) inside [0,1]. Throughout that interval |u|>=S/2.
Among intervals of this length, the integral of (1-t)^2 is smallest
at the right endpoint and equals delta^3/3. Therefore any weight
w(t)>=c(1-t)^2 satisfies

\[
\boxed{
\int_0^1u(t)^2w(t)\,dt
\ge\frac{cS^2}{6144n^9}.
}
\tag{5.2}
\]

This is deliberately a coarse polynomial-factor estimate. Its role is
to preserve the exact exponential rate, not optimize polynomial factors.

For nu and sigma it gives, respectively,

\[
L_\nu(u^2)\ge\frac{S^2}{12288n^9},\qquad
L_\sigma(u^2)\ge\frac{S^2}{24576n^9}.
\tag{5.3}
\]

All steps use finite polynomial expansions and elementary integration.

## 6. Exact exterior exponential rate

Put rho=3+2sqrt(2). The same Chebyshev expansion gives

\[
|u(-1)|\le S+2S\sum_{k=1}^nT_k(3)
<4S\rho^n.
\]

Thus u(-1)=1 implies S>=1/(4rho^n). Combining with (5.3),

\[
\Lambda_n(\sigma,-1)
\ge\frac{\rho^{-2n}}{393216n^9}.
\]

For the upper bound, use the trial polynomial
T_n(2t-1)/T_n(-3). Since sigma([0,1])=eta(3)<1 and
T_n(3)>rho^n/2,

\[
\Lambda_n(\sigma,-1)<4\rho^{-2n}.
\]

The bridge (3.4) therefore yields

\[
\boxed{
\frac{\rho^{-2n}}{294912n^9}
\le\widetilde E_n
<\frac{16}{3}\rho^{-2n}.
}
\tag{6.1}
\]

In particular,

\[
\boxed{
\lim_{n\to\infty}\widetilde E_n^{1/n}
=(3+2\sqrt2)^{-2}.
}
\tag{6.2}
\]

This is an exact exponential rate, not merely a geometric upper bound.
It does not assert a full equivalent C*rho^(-2n) or identify a prefactor.

## 7. Monic norms and Hankel determinant asymptotics

For the weight (1-t)^2/2, a finite Rodrigues calculation gives the exact
monic squared minimum

\[
h_n^J=\frac1{2(2n+3)\binom{2n+2}{n}^{\,2}}
\ge\frac1{32(2n+3)16^n}.
\]

The complete Rodrigues derivation is recorded in section 5.2 of the
companion negative-evaluation note.

Since nu dominates this weight, h_n^nu>=h_n^J. The monic Chebyshev
trial polynomial 2*4^(-n)T_n(2t-1), whose supremum is at most 2*4^(-n),
gives h_n^nu<=4*16^(-n), since nu has total mass 1. Thus

\[
\boxed{
\frac{16^{-n}}{32(2n+3)}
\le h_n^\nu\le4\,16^{-n},
\qquad
(h_n^\nu)^{1/n}\longrightarrow\frac1{16}.
}
\tag{7.1}
\]

The harmless n=0 case can be treated separately; h_0^nu=1.

Using the exact product (2.2),

\[
\log\Delta_n
=-\frac{n(n-1)}2\log16+O(n\log n)
=-n^2\log4+O(n\log n).
\]

Consequently,

\[
\boxed{\Delta_n^{1/n^2}\longrightarrow\frac14.}
\tag{7.2}
\]

This checks the coefficient of n^2 explicitly: summing j*log16 from
j=0 to n-1 introduces the factor 1/2.

The same lower-weight and Chebyshev argument also proves regularity of
mu and sigma: their monic squared norms have nth-root limit 1/16.
No prime number theorem or arithmetic denominator estimate is involved.

## 8. Global values and normalized coefficient growth

For the monic polynomial pi_n, define

\[
I_n^+=L_\mu(\pi_n^2),\qquad I_n^-=L_\sigma(\pi_n^2).
\]

Clearly h_n^nu/2 <= I_n^- <= h_n^nu. Also I_n^+>=h_n^nu.
By (5.3), the supremum squared of pi_n is at most
12288 n^9 h_n^nu. Since mu has finite mass,

\[
I_n^+\le12288\zeta(3)n^9h_n^\nu.
\]

Hence both I_n^+ and I_n^- have nth-root limit 1/16.

The exact error identities are

\[
E_n=\frac{I_n^+}{\pi_n(1)^2},\qquad
\widetilde E_n=\frac{4I_n^-}{3\pi_n(-1)^2}.
\]

Combining (4.1), (6.2), and (7.1) proves

\[
\boxed{
\pi_n(1)^{1/n}\longrightarrow\frac14,\qquad
|\pi_n(-1)|^{1/n}\longrightarrow\frac{\rho}{4}.
}
\tag{8.1}
\]

By (1.3),

\[
|p_n(-1)|^{1/n}\longrightarrow\rho.
\]

All roots are positive, so the coefficients of pi_n alternate in sign.
Since pi_n(1)>0, this implies the exact identity
sum_i |c_(n,i)|=|p_n(-1)|. Therefore

\[
\boxed{
\left(\sum_{i=0}^n|c_{n,i}|\right)^{1/n}
\longrightarrow3+2\sqrt2.
}
\tag{8.2}
\]

Likewise, the leading coefficient of the normalized p_n has nth-root
limit 4. These describe real coefficient growth and cancellation.
They do not determine the size of the least common integer denominator.

From S_n=Delta_n*pi_n(1), one also obtains

\[
S_n^{1/n^2}\longrightarrow\frac14,\qquad
(S_n/\Delta_n)^{1/n}\longrightarrow\frac14.
\tag{8.3}
\]

## 9. Global unreduced-height consequences: a separate bridge

Let A_n=kappa_n*pi_n be the primitive integer coefficient polynomial
with positive leading coefficient kappa_n. Since all roots lie in (0,1),
A_n(1)>0. The independent all-order arithmetic lemma is

\[
(\ell_{2n}/\ell_n)^3\mid\kappa_n,
\quad\text{hence}\quad
\ell_n^3\kappa_n\ge\ell_{2n}^3.
\]

The elementary bound ell_m>=2^(m-1) gives

\[
\liminf(\ell_n^3\kappa_n)^{1/n}\ge64.
\tag{9.1}
\]

For the original roots, the natural primitive multiplier is

\[
Q_n^{\rm raw,+}=\ell_n^3A_n(1)
=\ell_n^3\kappa_n\pi_n(1).
\]

The analytic shape limit (8.1), combined with (9.1), yields

\[
\boxed{
\liminf(Q_n^{\rm raw,+})^{1/n}\ge16,\qquad
\liminf(Q_n^{\rm raw,+}E_n)^{1/n}\ge16.
}
\tag{9.2}
\]

Thus the original primitive unreduced positive form grows at least
exponentially. This is a global consequence, not a finite probe.

For negative evaluation, put M_n=|A_n(-1)|. The exact primitive
unreduced form from the companion note is

\[
J_n^-=\frac{4\ell_n^3\kappa_n I_n^-}{|\pi_n(-1)|}.
\]

The same analytic and arithmetic edges give the sharper rate obstruction

\[
\boxed{
\liminf(J_n^-)^{1/n}\ge\frac{16}{3+2\sqrt2}>1.
}
\tag{9.3}
\]

The proposed direct Chebyshev clearing ratio has the same lower root
bound:

\[
\liminf
\left(\frac{\ell_n^3M_n}{T_n(3)^2}\right)^{1/n}
\ge\frac{16}{3+2\sqrt2}.
\]

These statements concern specified unreduced integer normalizations.
They do not bound the cancelling gcd and do not rule out a different
reduced or modular arithmetic construction.

There is a corresponding determinant-scale consequence. Since
ell_(2n)^3 clears every entry of the n-by-n difference matrix,

\[
s_n=\ell_{2n}^{3n}S_n
\]

is a positive integer. Its n^2-scale obeys

\[
\boxed{\liminf s_n^{1/n^2}\ge64\cdot\frac14=16.}
\tag{9.4}
\]

Multiplying by the further factor ell_(2n)^3 or by the polynomially
small E_n does not reduce this lower n^2-root limit. This concerns the
unreduced cofactor normalization, not the primitive or reduced
denominator.

## 10. A sourced endpoint profile, separate from the elementary chain

The preceding rate and determinant results are proved in this note.
A stronger local shape statement follows from a primary theorem of
D. S. Lubinsky, Theorem 1.1 in
[Pointwise Asymptotics for Orthonormal Polynomials at the Endpoints of the Interval via Universality](https://lubinsky.math.gatech.edu/Research%20papers/OrthPolyAsymptoticsviaUnivJan22018Vn5.pdf)
(published in IMRN 2020, DOI
[10.1093/imrn/rny042](https://doi.org/10.1093/imrn/rny042)).

The theorem applies to regular measures with the stated power-weight
behavior near the endpoint. Regularity was proved in section 7.
After mapping [0,1] to [-1,1], nu has endpoint exponent alpha=2;
multiplying the measure by a positive constant does not affect a
normalized polynomial ratio. The resulting application is

\[
\boxed{
p_n\!\left(1-\frac{z^2}{4n^2}\right)
\longrightarrow\frac{8J_2(z)}{z^2},
}
\tag{10.1}
\]

uniformly for z in compact subsets of the complex plane, with the
right-hand side interpreted as 1 at z=0.

For example, coefficient comparison at z=0 gives

\[
\frac{p_n'(1)}{n^2}\longrightarrow\frac13.
\tag{10.2}
\]

This explains the n^-2 endpoint scale of the actual normalized
annihilator. It is a sourced theorem application, not a claim that the
project already formalizes Bessel universality.

For standard terminology and the general kernel/recurrence/Markov
framework, see the primary reference
[NIST DLMF §18.2](https://dlmf.nist.gov/18.2).
The exact identifications in sections 2–3 were derived for the present
moments rather than assumed from that reference.

## 11. What is proved, and what is not

Proved in the elementary chain:

- the exact Christoffel and reproducing-kernel interpretation;
- the endpoint rate E_n~n^-4;
- the exterior error root rate rho^-2;
- the monic moment-norm root scale 1/16;
- the Hankel determinant n^2-root limit 1/4;
- the two monic evaluation root limits and normalized coefficient
  l1 growth;
- global unreduced-height obstructions when combined with the separate
  leading-divisibility lemma.

Not proved:

- a value for the n^-5 correction coefficient of E_n;
- a full expansion in powers of 1/n;
- pointwise n^5(r_(n+1)-r_n)->4;
- a sharp constant prefactor for the reflected geometric error;
- sufficient reduced-denominator cancellation or factorial-residue
  separation for irrationality.

The logarithmic singularity at the left endpoint means that a full
classical analytic-weight expansion cannot be assumed without checking
its hypotheses. The endpoint profile alone does not establish such an
expansion.

## 12. Suggested next formal edges and bridges

A useful next algebraic edge should state an abstract moment-compatible
orthogonality package and prove exact completion at evaluation 1 and -1.
Its output is a unique extremizer; it should not contain any target
asymptotic assumption.

A useful independent analytic edge should establish (5.2), the
Chebyshev exterior upper/lower bounds, and the monic norm comparison.
It can quantify over all polynomials and the three concrete weights,
without mentioning the selected rational roots.

Only after both edges exist should an identification bridge specialize
the actual annihilator and second-kind readouts, obtaining (3.3)–(3.4)
and then the asymptotic conclusions. A further bridge can combine the
analytic evaluation limits with leading-coefficient divisibility to
obtain (9.2)–(9.3).

This ordering makes the dependencies reviewable. The bridge adds an
identification that neither independent edge contains by itself.

