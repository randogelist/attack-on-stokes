# Tightening the Euler identity around the actual zeta(7) approximants

Date: 6 December 2026  
Stage: B-Tier derivations; new formal edges are prepared until matching native evidence is recorded  
Scope: exact Euler remainder, rational enclosures, moment inequalities, and adjacent-root certificates

The earlier native conditional spine is a separate checked result. Nothing in
this packet by itself records a native pass for the new constructions.

## 1. Fixed data and the exact remainder

Put alpha = zeta(7), and define

$$
a_J=\sum_{r=0}^{J}(-1)^r\binom Jr\frac1{(r+1)^7},\qquad
L_J=\frac{64}{63}\sum_{j=0}^{J-1}2^{-j-1}a_j,
\qquad E_J=\alpha-L_J.
$$

All a_J and L_J are rational. Let

$$
w(t)=\frac{t^6e^{-t}}{720},\quad
y(t)=\frac{1-e^{-t}}2,\quad
K(t)=\frac{64}{63}\frac{w(t)}{1+e^{-t}},\qquad t>0.
$$

The scalar integral identity for reciprocal seventh powers gives

$$
a_J=\int_0^\infty w(t)(1-e^{-t})^J\,dt.
$$

The finite geometric identity

$$
\sum_{j=0}^{J-1}\frac{(1-e^{-t})^j}{2^{j+1}}
=\frac{1-y(t)^J}{1+e^{-t}}
$$

and the exact eta/zeta integral therefore give

$$
\boxed{E_J=\int_0^\infty K(t)y(t)^J\,dt.}
$$

This derives the model from the exact Euler formula and exact integral
readouts. The coarse enclosure alone would not identify this measure.
On t>0, K(t)>0 and 0<y(t)<1/2. All displayed scalar integrands are
integrable: the additional factors are bounded and K is integrable.

## 2. Positive differences and complete monotonicity

For any sequence f, write Delta f_J = f_(J+1)-f_J. For all natural J,k,

$$
(-1)^k\Delta^k a_J
=\int_0^\infty w(t)(1-e^{-t})^J e^{-kt}\,dt
=\sum_{r=0}^J(-1)^r\binom Jr\frac1{(r+k+1)^7}>0.
$$

In particular, 0<a_J<=a_0=1, and a_J decreases to zero. The limit follows
by dominated convergence: (1-e^(-t))^J tends to zero at every finite t>0,
and w is an integrable dominating function.

The actual error sequence is strictly completely monotone:

$$
(-1)^k\Delta^k E_J
=\int_0^\infty K(t)y(t)^J(1-y(t))^k\,dt>0.
$$

Its rescaling F_J=2^J E_J is also strictly completely monotone:

$$
(-1)^k\Delta^k F_J
=\int_0^\infty K(t)(2y(t))^J(1-2y(t))^k\,dt>0.
$$

For k>=1, the unscaled difference has the finite rational readout

$$
(-1)^k\Delta^k E_J
=\frac{64}{63\,2^{J+k}}
\sum_{r=0}^J\sum_{s=0}^{k-1}
(-1)^r\binom Jr\binom{k-1}s\frac1{(r+s+1)^7}.
$$

This follows by cancelling one factor 1+e^(-t) in the moment integral.
Its strict positivity is supplied by the integral, even though its finite
expansion contains alternating terms.

These are mathematical consequences in this packet. A native result for
one scalar enclosure does not automatically formalize every higher-difference
statement recorded here.

## 3. A sharper rational enclosure directly from the base identity

Define the positive rational increment

$$
d_J=L_{J+1}-L_J=\frac{64}{63\,2^{J+1}}a_J.
$$

Since d_J=E_J-E_(J+1)=integral K y^J(1-y), and 1/2<1-y<1,

$$
\boxed{d_J<E_J<2d_J.}
$$

Equivalently,

$$
\boxed{L_{J+1}<\alpha<2L_{J+1}-L_J.}
$$

Both endpoints are rational. Nonstrict versions are sufficient for the
formal receivers. The new upper error bound is

$$
E_J<\frac{64}{63\,2^J}a_J.
$$

Relative to the original bound 64/(63*2^J), the improvement factor is a_J,
which tends to zero. This improvement is analytic; it supplies no new
cancellation in the reduced denominators of the approximants.

The same support calculation gives, for every natural h,

$$
0<E_{J+h}\le 2^{-h}E_J.
$$

For h>=1 the inequality is strict. Thus, for any h>=1,

$$
0<\alpha-L_{J+h}
\le\frac{L_{J+h}-L_J}{2^h-1}.
$$

The h=1 enclosure above is the first instance.

## 4. Gram positivity and the variational approximation

Let H_(J,m)=[E_(J+i+j)] for 0<=i,j<=m. If
Q(y)=sum_(i=0)^m a_i y^i, then finite linearity gives

$$
a^T H_{J,m}a=\int_0^\infty K(t)y(t)^J Q(y(t))^2\,dt.
$$

This quadratic form is strictly positive when a is nonzero. A nonzero
polynomial cannot vanish throughout (0,1/2), the map y(t) covers that
interval, and K(t)y(t)^J is positive. Continuity supplies an interval with
positive integral. Integrability follows by bounding the polynomial on
[0,1/2].

Retain the actual rational determinant pencil and root:

$$
\Phi_{J,m}(X)=\det[X-L_{J+i+j}]_{0\le i,j\le m},\quad
s_{J,m}=\Phi_{J,m}(1)-\Phi_{J,m}(0),\quad
\rho_{J,m}=-\Phi_{J,m}(0)/s_{J,m}.
$$

The determinant/variational bridge identifies the positive error

$$
\varepsilon_{J,m}=\alpha-\rho_{J,m}
=\min_{\deg Q\le m,\ Q(1)=1}
\int_0^\infty K(t)y(t)^J Q(y(t))^2\,dt>0.
$$

The following arguments use both the universal minimum inequality and an
attained minimizer. They apply to these fixed rational roots, not to an
independently selected approximation sequence.

## 5. Shift contraction without a Chebyshev input

Take an attained normalized minimizer Q for (J,m). Use the same polynomial
as a trial at (J+h,m). Since 0<y<1/2,

$$
\boxed{
0<\varepsilon_{J+h,m}\le2^{-h}\varepsilon_{J,m}.
}
$$

No Chebyshev trial construction is required for this implication.
The inequality is strict for h>=1, although its nonstrict version suffices
for the certificate. For every fixed m, the roots increase strictly in J
and tend to alpha; the error is bounded by 2^(-J)*epsilon_(0,m).

For h>=1 put

$$
\delta_{J,m,h}=\rho_{J+h,m}-\rho_{J,m}.
$$

The contraction rearranges to

$$
(2^h-1)\varepsilon_{J+h,m}\le\delta_{J,m,h}.
$$

Consequently delta is a strictly positive rational, and

$$
\boxed{
0<\alpha-\rho_{J+h,m}
\le\frac{\rho_{J+h,m}-\rho_{J,m}}{2^h-1}.
}
$$

For consecutive indices this is the particularly simple enclosure

$$
\boxed{
\rho_{J+1,m}<\alpha
\le2\rho_{J+1,m}-\rho_{J,m}.
}
$$

The upper endpoint, lower endpoint, and error envelope are all computed
from rational determinants of the original Euler sums.

## 6. The adjacent-root certificate and conditional frontier

For the consecutive-index route define

$$
r=\rho_{J+1,m},\quad q=\operatorname{den}(r),\quad
\delta=\rho_{J+1,m}-\rho_{J,m}>0.
$$

For any B>=1, the purely rational test

$$
\boxed{Bq\delta<1}
$$

excludes all rational values of alpha with reduced denominator at most B.
Indeed, if alpha=a/b with 1<=b<=B and r=p/q, then

$$
1\le aq-bp=bq(\alpha-r)\le bq\delta\le Bq\delta<1,
$$

a contradiction. If delta=u/v in lowest terms, the finite test is the
integer inequality B*q*u<v.

The resulting conditional frontier is

$$
\boxed{
\begin{gathered}
\text{Actual Euler moment model}
\quad+\quad\text{actual determinant/variational bridge},\\
\forall B\ge1\ \exists J,m:\
B\,\operatorname{den}(\rho_{J+1,m})
\bigl(\rho_{J+1,m}-\rho_{J,m}\bigr)<1
\quad\Longrightarrow\quad\zeta(7)\notin\mathbb Q.
\end{gathered}
}
$$

This receiver bypasses the separate Chebyshev input. Once the moment
construction is formalized, its remaining inputs are the determinant
bridge and the displayed arithmetic admission.

The arithmetic admission is sufficient only. It has not been derived, is
not asserted equivalent to irrationality, and could fail for this particular
family even if alpha is irrational. A finite collection of successful
certificates does not establish its quantifier over every B.

This is an additional route using the same approximants. It is not asserted
globally weaker than the earlier Chebyshev admission: shifting J changes
the target rational denominator, and the earlier witnesses could have J=0.

## 7. A direct improvement of the existing Chebyshev certificate

Where the Chebyshev trial bridge is available, let C_m=T_m(3). Replacing
the coarse Euler error by Section 3 gives

$$
0<\alpha-\rho_{J,m}\le\frac{2d_J}{C_m^2}.
$$

Thus the same-index test can be weakened to

$$
\boxed{2B\,\operatorname{den}(\rho_{J,m})d_J<C_m^2.}
$$

Unlike a comparison between adjacent-index admissions, this is a direct
improvement at the identical root and denominator: 2d_J is at most the
previous Euler envelope, with relative factor a_J tending to zero.
It remains a sufficient arithmetic condition, with no established cofinal
witness family.

## 8. Optional degree contraction: paper edge

The full Chebyshev estimate is not needed to obtain an elementary decrease
in the degree parameter. If Q is an attained normalized degree-m minimizer,
put R(y)=(4y-1)Q(y)/3. Then R(1)=1, deg R<=m+1, and
R(y)^2<=Q(y)^2/9 on [0,1/2]. Hence

$$
\varepsilon_{J,m+1}\le\frac19\varepsilon_{J,m},\qquad
0<\alpha-\rho_{J,m+1}
\le\frac{\rho_{J,m+1}-\rho_{J,m}}8.
$$

More generally, repeated degree and shift steps give

$$
\varepsilon_{J+h,m+k}
\le2^{-h}9^{-k}\varepsilon_{J,m}.
$$

For h+k>=1 this yields the rational envelope

$$
0<\alpha-\rho_{J+h,m+k}
\le\frac{\rho_{J+h,m+k}-\rho_{J,m}}{2^h9^k-1}.
$$

This optional degree edge is a paper derivation here. It is not included in
any native claim for a separately implemented J-shift module. Its factor
9^(-k) is weaker than the full Chebyshev minimax normalization, but its
construction is just multiplication by one fixed linear polynomial.

## 9. Evidence discipline and remaining work

- The exact moment and positivity arguments above strengthen the structural
  use of the original identity.
- The J-shift receiver isolates a route that needs no Chebyshev bridge.
- The sharper same-index Euler envelope improves the older numerical test.
- The new arithmetic admissions are open; no determinant-denominator
  cancellation or unconditional irrationality is claimed.
- Matching source, worker, target, terminal result, and printed dependencies
  are required before any new formal edge is marked native-passed.
