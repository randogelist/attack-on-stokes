# Euler–Hankel errors when the degree grows with the shift

Date: 6 December 2026  
Stage: complete paper derivation; no native acceptance claimed for the new asymptotic results  
Scope: the actual Euler–Hankel roots of zeta(7), their adjacent gaps, and the analytic part of the degree-escape argument

## 1. Fixed objects and the constructed starting point

Write alpha=zeta(7), retain the original rational Euler sums L_J, and set

$$
E_J=\alpha-L_J,\qquad
\varepsilon_{J,m}=\alpha-\rho_{J,m},\qquad
\delta_{J,m}=\rho_{J+1,m}-\rho_{J,m}.
$$

Here rho_(J,m) is the same rational root of the determinant pencil
det[X-L_(J+i+j)] used in the constructed conditional spine. The indices
J,m are nonnegative integers. No replacement approximation family is used.

The existing AX01 and AX02 constructions supply the exact positive moment
representation and the attained variational identity

$$
\varepsilon_{J,m}
=\min_{\substack{Q\in\mathbb R[y],\ \deg Q\le m\\Q(1)=1}}
\int_0^{1/2}y^J Q(y)^2\,d\nu(y)>0.
\tag{1}
$$

They also supply the half-contraction and its adjacent consequence:

$$
0<\varepsilon_{J+1,m}\le\tfrac12\varepsilon_{J,m},
\qquad
\varepsilon_{J+1,m}\le\delta_{J,m}\le\varepsilon_{J,m}.
\tag{2}
$$

The exact native source is [e69c4083e092def1318ac7479bf0061af504f8cb](https://github.com/randogelist/attack-on-stokes/tree/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta): see the [moment construction](https://github.com/randogelist/attack-on-stokes/blob/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta/OddZetaConditional/Zeta7EulerMomentConstruction.lean), [variational construction](https://github.com/randogelist/attack-on-stokes/blob/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta/OddZetaConditional/Zeta7EulerVariationalConstruction.lean), and [supplied structural endpoints](https://github.com/randogelist/attack-on-stokes/blob/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta/OddZetaConditional/Zeta7EulerStructuralClosure.lean). The changes of variables and the new estimates below are paper results, not an extension of that native receipt.

## 2. The actual density

Put c=64/(63*720)=4/2835. In the existing t-coordinate the error is

$$
E_J=c\int_0^\infty
\frac{t^6e^{-t}}{1+e^{-t}}
\left(\frac{1-e^{-t}}2\right)^Jdt.
$$

First set x=e^(-t), then y=(1-x)/2. These substitutions give

$$
d\nu(y)=w(y)\,dy,\qquad
w(y)=c\,\frac{[-\log(1-2y)]^6}{1-y},
\quad 0<y<\tfrac12.
\tag{3}
$$

The density is positive and increasing on this interval. In particular,
for every fixed 0<a<b<1/2,

$$
w(y)\ge w(a)>0\quad(a\le y\le b).
\tag{4}
$$

Restricting the positive integral in (1) to [a,b] therefore gives, for every
normalized polynomial Q of degree at most m,

$$
\int_0^{1/2}y^JQ(y)^2w(y)\,dy
\ge w(a)a^J\int_a^b Q(y)^2\,dy.
\tag{5}
$$

The remaining estimate is a finite-dimensional polynomial evaluation bound.

## 3. A uniform lower bound from Legendre polynomials

For fixed a,b as above, define

$$
z=\frac{2-a-b}{b-a}>1,\qquad
R=z+\sqrt{z^2-1}>1,\qquad
C_{a,b}=(b-a)w(a)>0.
$$

The rescaled Legendre polynomials

$$
\phi_k(y)=\sqrt{\frac{2k+1}{b-a}}
P_k\!\left(\frac{2y-a-b}{b-a}\right),\qquad 0\le k\le m,
$$

form an orthonormal basis for the degree-at-most-m polynomials in
L^2([a,b],dy). The required normalization is
integral_(-1)^1 P_k(x)^2 dx=2/(2k+1), as recorded in
[DLMF Table 18.3.1](https://dlmf.nist.gov/18.3#T1).

The Laplace integral for Legendre polynomials gives, for z>1,

$$
P_k(z)=\frac1\pi\int_0^\pi
\left(z+\sqrt{z^2-1}\cos\theta\right)^k d\theta,
\qquad 0<P_k(z)\le R^k.
\tag{6}
$$

This is the exterior-real form of [DLMF 18.10.5](https://dlmf.nist.gov/18.10.E5).
One can pass from the displayed trigonometric formula there by expanding
the integer power: odd cosine moments vanish, and the remaining expression
is a polynomial in z. Its equality on (-1,1) therefore proves the same
polynomial identity for z>1. The bound follows directly since the base of
the integrand lies between z-sqrt(z^2-1)>0 and R.

Expand Q=sum c_k phi_k. Orthonormality and Cauchy–Schwarz yield

$$
|Q(1)|^2
\le\left(\int_a^bQ(y)^2dy\right)
\sum_{k=0}^m\phi_k(1)^2.
$$

By (6), the second factor is bounded explicitly:

$$
\sum_{k=0}^m\phi_k(1)^2
\le\frac1{b-a}\sum_{k=0}^m(2k+1)R^{2k}
\le\frac{(m+1)^2R^{2m}}{b-a}.
$$

Since Q(1)=1, inserting this inequality into (5) and minimizing proves

$$
\boxed{
\varepsilon_{J,m}
\ge C_{a,b}\,
\frac{a^J}{(m+1)^2R^{2m}}
\qquad(J,m\ge0).
}
\tag{7}
$$

All constants here are explicit and depend only on the chosen fixed
interval. In particular, they do not depend on J or m. This uniformity is
what permits a moving-degree conclusion. A fixed-degree asymptotic alone
would not justify that conclusion.

## 4. Every sublinear degree has the same exponential error rate

**Theorem: sublinear-degree Euler error rate.** For every sequence of
integer pairs (J_n,m_n) with J_n tending to infinity and m_n/J_n tending
to zero,

$$
\boxed{
\frac{\log\varepsilon_{J_n,m_n}}{J_n}\longrightarrow-\log2,
\qquad
\varepsilon_{J_n,m_n}^{1/J_n}\longrightarrow\frac12.
}
\tag{8}
$$

For the upper bound, the constant trial Q=1 and the original Euler
enclosure give

$$
0<\varepsilon_{J,m}\le E_J\le\frac{64}{63}\,2^{-J}.
\tag{9}
$$

For the lower bound, take logarithms of (7):

$$
\frac{\log\varepsilon_{J,m}}J
\ge\log a-\frac{2m}J\log R
-\frac{2\log(m+1)}J+\frac{\log C_{a,b}}J.
$$

Along the stated sequence, all three correction terms vanish. Indeed,
m/J tends to zero, and eventually m<=J, which bounds log(m+1)/J by
log(J+1)/J. Thus the lower limit is at least log a for every fixed
a<1/2. Choosing a arbitrarily close to 1/2, with a<b<1/2, proves that
the lower limit is at least -log 2. Equation (9) gives the matching upper
limit.

The result has a useful uniform formulation. For every eta>0 there exist
theta>0 and J_0 such that, for J>=J_0 and m<=theta J,

$$
e^{-(\log2+\eta)J}\le\varepsilon_{J,m}
\le\frac{64}{63}\,2^{-J}.
\tag{10}
$$

To obtain it directly, choose a with log a> -log2-eta/3, then choose
theta so that 2 theta log R<eta/3, and absorb the logarithmic and constant
terms of (7) for sufficiently large J. No uniform assertion about the
polynomial prefactor of the error is used.

## 5. Adjacent gaps and the arithmetic interface

The sandwich in (2) immediately extends (8) to the rational adjacent gap:

$$
\boxed{
\frac{\log\delta_{J_n,m_n}}{J_n}\longrightarrow-\log2,
\qquad
\delta_{J_n,m_n}^{1/J_n}\longrightarrow\frac12
\quad\text{when }m_n=o(J_n).
}
\tag{11}
$$

For the lower bound apply (8) at (J_n+1,m_n); the change from J_n+1 to
J_n in the logarithmic denominator tends to one. The upper bound follows
from delta_(J,m)<=epsilon_(J,m).

Let q_(J+1,m) be the reduced denominator of rho_(J+1,m). If a separate
arithmetic argument proves along such a path that

$$
\liminf\frac{\log q_{J_n+1,m_n}}{J_n}\ge\gamma,
\qquad\gamma>\log2,
$$

then (11) gives

$$
\liminf\frac{\log(q_{J_n+1,m_n}\delta_{J_n,m_n})}{J_n}
\ge\gamma-\log2>0.
\tag{12}
$$

Hence q*delta tends to infinity and the adjacent test B*q*delta<1 fails
eventually even for B=1. The prime-valuation and prime-product estimates
needed to supply gamma belong to the separate arithmetic argument. The
analytic estimate here neither assumes nor proves such denominator growth.

This interface also explains the scope of degree escape. An obstruction
on paths with J tending to infinity and m=o(J) does not exclude paths
with bounded J and m tending to infinity. Any eventual linear-degree
requirement must be stated with this distinction intact.

## 6. Optional refinement: the sharp asymptotic for each fixed degree

For each fixed nonnegative integer m, a sharper result is available:

$$
\boxed{
\varepsilon_{J,m}\sim
\frac{64}{63\cdot720}(m!)^2\,
2^{-J}\frac{(\log J)^6}{J^{2m+1}}
\qquad(J\longrightarrow\infty).
}
\tag{13}
$$

The proof is finite-dimensional after rescaling the actual moments. It
does not provide an error estimate uniform in m, so (13) must not be used
with m=m(J) growing.

### 6.1 Scaled moments and dominated convergence

In the x-coordinate of Section 2 put

$$
M_k(J)=\int_0^1
x^k(1-x)^J\frac{(-\log x)^6}{1+x}\,dx.
$$

For each fixed integer k>=0,

$$
\frac{J^{k+1}}{(\log J)^6}M_k(J)\longrightarrow k!.
\tag{14}
$$

Indeed, after u=Jx the expression on the left is

$$
\int_0^J u^k(1-u/J)^J
\frac{(1-\log u/\log J)^6}{1+u/J}\,du.
$$

Extend the integrand by zero outside (0,J), and restrict to J>=e. It
converges pointwise on u>0 to u^k e^(-u). On (0,J),

$$
0\le(1-u/J)^J\le e^{-u},\qquad
|1-\log u/\log J|^6\le(1+|\log u|)^6,
\qquad (1+u/J)^{-1}\le1.
$$

Thus a single dominating function is
u^k e^(-u)(1+|log u|)^6. It is integrable near zero because k>=0, and
integrable at infinity by exponential decay. This handles both the
logarithmic endpoint at zero and the moving endpoint u=J. Dominated
convergence proves (14); repeated integration by parts evaluates the limit
integral as k!.

### 6.2 Inverse-matrix scaling and the normalization constraint

Under y=(1-x)/2, the condition Q(1)=1 becomes P(-1)=1 for
P(x)=Q((1-x)/2). Put

$$
G_J=[M_{i+j}(J)]_{0\le i,j\le m},\qquad
v=(1,-1,\ldots,(-1)^m)^T.
$$

The variational identity becomes exactly

$$
\varepsilon_{J,m}
=c\,2^{-J}\frac1{v^TG_J^{-1}v}.
\tag{15}
$$

Let D_J=diag(1,J^(-1),...,J^(-m)), and set

$$
A_J=\left[\frac{J^{i+j+1}M_{i+j}(J)}{(\log J)^6}\right]_{i,j=0}^m.
$$

Then

$$
G_J=\frac{(\log J)^6}{J}D_JA_JD_J,
\qquad A_J\longrightarrow A=[(i+j)!]_{i,j=0}^m.
$$

The limiting matrix is positive definite and invertible. To see the
constant explicitly, let F=diag(0!,1!,...,m!) and let P be the lower
triangular Pascal matrix P_(i,k)=binom(i,k). Vandermonde's finite identity
gives A=FPP^TF. Consequently

$$
\det A=\prod_{i=0}^m(i!)^2,
\qquad (A^{-1})_{m,m}=\frac1{(m!)^2}.
\tag{16}
$$

The last equality follows from the principal cofactor; for m=0 use the
empty determinant convention. Continuity of finite matrix inversion now
gives A_J^(-1) tending to A^(-1).

Define the vector w_J by (w_J)_i=(-1)^i J^(i-m). Then

$$
v^TG_J^{-1}v
=\frac{J^{2m+1}}{(\log J)^6}\,w_J^TA_J^{-1}w_J,
\qquad w_J\longrightarrow(-1)^m e_m.
$$

The last quadratic expression tends to 1/(m!)^2 by (16). Substitution
into (15) proves (13).

For m=0, (15) is simply epsilon_(J,0)=c*2^(-J)*M_0(J), with leading
constant c. For m=1, the exact expression is

$$
\varepsilon_{J,1}
=c\,2^{-J}\frac{M_0M_2-M_1^2}{M_0+2M_1+M_2}.
$$

Using M_0~(log J)^6/J, M_1~(log J)^6/J^2 and
M_2~2(log J)^6/J^3 gives c*2^(-J)(log J)^6/J^3, agreeing with (13).

### 6.3 Sharpness of the adjacent rational envelope

For fixed m, (13) implies epsilon_(J,m)/epsilon_(J+1,m) tending to 2.
Therefore

$$
\frac{\delta_{J,m}}{\varepsilon_{J+1,m}}
=\frac{\varepsilon_{J,m}}{\varepsilon_{J+1,m}}-1
\longrightarrow1.
\tag{17}
$$

The rational adjacent envelope is asymptotically sharp at every fixed
degree. Writing N=J+1, the exact fixed-degree cofinal admission is therefore
equivalent to

$$
\liminf_{N\to\infty}
\frac{q_{N,m}(\log N)^6}{2^N N^{2m+1}}=0.
\tag{18}
$$

This is a characterization of the required reduced-denominator scale,
not a proof that the scale is attained. Finitely many indices cannot
supply all denominator budgets because each q*delta is strictly positive.
Thus the universal fixed-degree certificate forces an unbounded sequence
of indices, which justifies the limit-inferior formulation.

## 7. Evidence boundary

Equations (7)–(18), the density-coordinate presentation, and their proofs
are new paper derivations in this note. They have not been submitted as
Lean source or assigned a native pass. The previously checked AX01/AX02
theorems remain the exact starting interfaces. No cofinal arithmetic
admission, unconditional irrationality result, final certification,
database admission or theorem-binary publication is inferred from this
analytic note.
