# Constructing the Euler--Hankel determinant and minimum bridge

Date: 6 December 2026  
Stage: prepared source and complete mathematical derivation; native results are recorded separately  
Target: AX02 / MomentToDeterminantBridge for the actual zeta(7) Euler data

## 1. Fixed objects

Let alpha = zeta(7), retain the exact rational Euler sums L_J, and put

$$
E_J=\alpha-L_J,\qquad
H_{J,m}=[E_{J+i+j}]_{0\le i,j\le m},\qquad
u=(1,\ldots,1)^T.
$$

The already constructed EulerMomentModel identifies the quadratic form as
the integral of a polynomial square against the actual positive Euler
moment weight. It proves strict positivity for every nonzero vector. The
matrix is symmetric because J+i+j=J+j+i. Therefore H is positive definite.

All matrices below have size m+1, so u is nonzero even when m=0.

Define the actual rational pencil and root:

$$
\Phi_{J,m}(X)=\det[X-L_{J+i+j}],\quad
s_{J,m}=\Phi_{J,m}(1)-\Phi_{J,m}(0),\quad
\rho_{J,m}=-\Phi_{J,m}(0)/s_{J,m}.
$$

The aim is to construct all fields of EulerHankelVariational for these
fixed rational objects, without assuming any irrationality statement.

## 2. First generic edge: the normalized quadratic minimum

For any real positive definite finite matrix H and nonzero vector u, put

$$
k=u^T H^{-1}u>0,\qquad v=H^{-1}u/k.
$$

The inverse is positive definite. Consequently k>0. Direct multiplication
gives

$$
u^Tv=1,\qquad Hv=u/k,\qquad v^THv=1/k.
$$

If u^Ta=1, symmetry and expansion give

$$
(a-v)^TH(a-v)=a^THa-1/k\ge0.
$$

Thus the minimum is attained, with explicit minimizer v:

$$
\boxed{\min_{u^Ta=1}a^THa=\frac1{u^TH^{-1}u}>0.}
$$

This edge uses ordinary finite positive-definite matrix algebra. It is
implemented independently of zeta and of the Euler integral construction.

## 3. Second generic edge: the rank-one determinant

The matrix determinant lemma yields, for every real t,

$$
\boxed{\det(H+tuu^T)=\det(H)(1+t\,u^TH^{-1}u).}
$$

Both det(H) and k are positive. Hence this determinant is affine in t with
strictly positive slope det(H)*k. The generic determinant edge is also
independent of zeta.

## 4. Actual Euler adapter

After casting rational entries into the reals, the actual pencil matrix is

$$
[X-L_{J+i+j}]=H_{J,m}+(X-\alpha)uu^T.
$$

The cast commutes with the finite determinant. Applying the rank-one edge
gives

$$
\Phi_{J,m}(X)=\det(H_{J,m})\bigl(1+(X-\alpha)k_{J,m}\bigr),
\qquad k_{J,m}=u^TH_{J,m}^{-1}u>0.
$$

In particular,

$$
s_{J,m}=\det(H_{J,m})k_{J,m}>0.
$$

This proves that the total rational division used to define rho has a
nonzero denominator. Substituting Phi(0) and the slope gives

$$
\rho_{J,m}=\alpha-\frac1{k_{J,m}}.
$$

The exact positive error and attained minimum therefore agree:

$$
\boxed{
0<\alpha-\rho_{J,m}
=\frac1{u^TH_{J,m}^{-1}u}
=\min_{\sum_i a_i=1}a^TH_{J,m}a.
}
$$

The rationality of rho comes from its original rational determinant
definition. The real inverse formula identifies the same approximation;
it does not replace the approximation family.

## 5. Supplied fields and reduced frontier

The adapter supplies all five fields of EulerHankelVariational:

1. The rational pencil is affine with its defined slope.
2. Its slope is strictly positive.
3. The actual root error is strictly positive.
4. That error bounds every normalized Gram energy from below.
5. A normalized vector attains the error.

It exposes both the general moment-to-variational implication and its
actual instantiation using the already constructed moment model.

The existing adjacent-root contraction receiver can then supply the
unconditional structural enclosure

$$
\boxed{
\rho_{J+1,m}<\zeta(7)
\le 2\rho_{J+1,m}-\rho_{J,m}.
}
$$

Put delta_(J,m)=rho_(J+1,m)-rho_(J,m)>0. The remaining sufficient
arithmetic admission is

$$
\boxed{
\forall B\ge1\ \exists J,m:\
B\,\operatorname{den}(\rho_{J+1,m})\,
\bigl(\rho_{J+1,m}-\rho_{J,m}\bigr)<1.
}
$$

For alpha=a/b and b<=B, the positive integer aq-bp would be at most
B*q*delta<1, a contradiction. This is the already checked generic
rational-separation argument specialized to the constructed structures.

The admission is sufficient only and remains open. This construction
provides no cofinal witness family, no denominator-cancellation theorem,
and no unconditional irrationality claim.

The original Chebyshev route is preserved. Its remaining inputs are the
Chebyshev trial bridge and original denominator admission. The adjacent
route has a distinct arithmetic admission and does not require the
Chebyshev bridge.

## 6. Source and evidence organization

The generic quadratic-minimum and rank-one determinant edges are checked
before connecting the actual Euler adapter. Their work-check target is

    +OddZetaConditional.PositiveQuadraticRankOneWorkCheck:leanArts

The full adapter and one-input receiving target is

    +OddZetaConditional.Zeta7EulerVariationalWorkCheck:leanArts

Native work evidence must bind each result to its exact source, request,
worker, target, run, attempt and terminal receipt. Printed dependency
reports distinguish ordinary proof parameters from research axioms.
Prepared source is not a native pass, and a native work pass is not final
certification, database admission or theorem-binary publication.
