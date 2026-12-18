# FDSP osculating P-functional — higher-order shared-parameter test

**Endpoint:** FDSP_OSCULATING_P_FUNCTIONAL  
**Status:** exact analytic dichotomy and first two jet formulas; on-paper derivation.  
**Purpose:** use the native one-parameter FDSP deformation without pretending it has a full-rank Jacobian.

## 1. Native finite-coordinate curve

Fix a finite coordinate set \(I\) and the shared-parameter analytic curve
\[
\Psi_I(t)=\bigl(G_i(t)\bigr)_{i\in I},\qquad \Psi_I(0)=Z_I.
\]
For a polynomial \(P\in\mathbb C[X_i:i\in I]\) satisfying \(P(Z_I)=0\), define
\[
Q_P(t)=P(\Psi_I(t)).
\]
Since each \(G_i\) is analytic near zero and \(P\) is a polynomial,
\(Q_P\) is a one-variable analytic function near zero and \(Q_P(0)=0\).

This uses only the native shared parameter \(t\).

## 2. First-order response

Write
\[
v_i=G_i'(0),\qquad g_i=(\partial_iP)(Z_I).
\]
The chain rule gives
\[
Q_P'(0)=\sum_{i\in I}g_i v_i
=\mathfrak P_P(v).
\]
For the FDSP boundary coefficients already derived,
\[
v_{k,m}=(k+1)\frac{a_{k+1}}{a_k}\zeta^{(m)}(2k+5)\ne0.
\]
But the fact that every component \(v_i\) is nonzero does not imply
\(g^Tv\ne0\) for every nonzero gradient \(g\). This is the one-dimensional
tangent-separation obstruction.

## 3. Second-order response

Let \(w_i=G_i''(0)\), and let \(H_P(Z_I)\) be the Hessian matrix of \(P\).
Differentiating the composition twice gives
\[
\boxed{
Q_P''(0)=g^T w+v^T H_P(Z_I)v.
}
\]
Thus if \(Q_P'(0)=0\), the second-order test is not merely the gradient
paired with another arbitrary tangent: it also contains the curvature of
the polynomial relation hypersurface along \(v\).

Equivalently, the second Taylor coefficient is
\[
[t^2]Q_P(t)
=\frac12\left(g^Tw+v^TH_P(Z_I)v\right).
\]

## 4. General higher-order osculating functional

For \(r\ge1\), define
\[
\mathfrak O_{P,r}(\Psi_I)
:=Q_P^{(r)}(0)
=\left.\frac{d^r}{dt^r}P(\Psi_I(t))\right|_{t=0}.
\]
It is a finite polynomial expression in:
- the derivatives \(\partial^\alpha P(Z_I)\) for \(|\alpha|\le r\);
- the curve jets \(G_i^{(j)}(0)\) for \(1\le j\le r\).

The multivariate Faà di Bruno formula supplies this expression. The first
two cases are:
\[
\mathfrak O_{P,1}= \sum_i \partial_iP(Z_I)G_i'(0),
\]
\[
\mathfrak O_{P,2}
=\sum_i\partial_iP(Z_I)G_i''(0)
+\sum_{i,j}\partial_{ij}P(Z_I)G_i'(0)G_j'(0).
\]

Define the vanishing order
\[
\nu(P\circ\Psi_I)=
\min\{r\ge1:\mathfrak O_{P,r}(\Psi_I)\ne0\}
\]
when this set is nonempty.

## 5. Exact analytic dichotomy

Because \(Q_P\) is analytic and \(Q_P(0)=0\), exactly one of the following
holds:

**Finite contact:** there exists a least \(r\ge1\) such that
\[
\mathfrak O_{P,r}(\Psi_I)\ne0.
\]
Then
\[
Q_P(t)=\frac{\mathfrak O_{P,r}(\Psi_I)}{r!}t^r+O(t^{r+1}),
\]
so the numerical relation is broken at finite order along the native
shared-parameter curve.

**Persistent relation:** every derivative vanishes:
\[
\mathfrak O_{P,r}(\Psi_I)=0\quad\text{for all }r\ge0.
\]
Analyticity then implies
\[
P(\Psi_I(t))\equiv0
\]
on a neighborhood of zero. The curve lies in the polynomial relation
hypersurface.

This dichotomy is exact. It does not assert which branch holds for the
actual arithmetic relation ideal.

## 6. Consequence for P-ADMISSION

The first-order P-functional is the first member of an osculating hierarchy.
If it vanishes on the native tangent, do not infer failure of detection.
Compute the next osculating response.

A finite nonzero osculating response proves that the shared FDSP curve
leaves the relation variety, with a precisely quantified order of contact.
If every response vanishes, the relation persists along this curve and
requires a different deformation or an independent arithmetic argument.

Crucially, finite contact still does not contradict \(P(Z_I)=0\). It only
shows that the relation is not an identity along the deformation. To use
function-germ algebraic independence, one still needs the numerical
relation-lifting implication recorded in WX-01.

## 7. Concrete coefficient access from the parent FDSP source

The parent source provides:
- the entire weight function and its Taylor coefficients;
- the identity for every iterated derivative of the weight at zero;
- the mixed Dirichlet evaluation identity for arbitrary complex \(t\).

These allow the curve jets \(G_i^{(r)}(0)\) to be calculated from the
higher Taylor coefficients of the fixed weight \(A_c\). The first derivative
is already explicit. The next PreLean task is to derive a closed formula for
all \(G_{k,m}^{(r)}(0)\), then assemble the finite Faà di Bruno sum.

The code \(c\) remains fixed throughout. Only the single analytic dilation
parameter \(t\) is differentiated.

## 8. Evidence boundary

The analytic dichotomy and first/second derivative identities are complete
on paper. The all-order FDSP coefficient formula and Lean formalization
remain open. No numerical algebraic independence conclusion is claimed.


## 9. All-order boundary jet formula

The parent Taylor identity gives, for every \(q\ge0\),
\[
\operatorname{iteratedDeriv}^{\,q}
\bigl(\operatorname{iteratedDeriv}^{\,k}A_c\bigr)(0)
=(k+q)!\,a_{k+q}.
\]
In the mixed Dirichlet series, each additional \(t\)-derivative contributes
a factor \(n^{-2}\). Consequently, for the normalized coordinate
\[
G_{k,m}(t)=\frac{1}{k!a_k}
\left.\partial_s^m\partial_t^kF(s,t)\right|_{s=3},
\]
the all-order boundary formula is
\[
\boxed{
G_{k,m}^{(q)}(0)
=
\frac{(k+q)!}{k!}\frac{a_{k+q}}{a_k}
\zeta^{(m)}(2k+2q+3).
}
\]
The case \(q=0\) recovers the arithmetic coordinate; \(q=1\) recovers the
first shared tangent coefficient.

This gives every curve jet needed by the finite Faà di Bruno expansion.
For fixed \(I\) and \(P\), each osculating response
\(\mathfrak O_{P,r}\) is therefore an explicit finite polynomial
combination of:
\[
\partial^\alpha P(Z_I),\qquad
\frac{(k+q)!}{k!}\frac{a_{k+q}}{a_k}
\zeta^{(m)}(2k+2q+3)
\quad (|\alpha|,q\le r).
\]

The analytic convergence and differentiation interchange are supplied by
the parent mixed-evaluation theorem in \(\operatorname{Re}s>1\), while the
Taylor coefficient at zero is supplied by the parent weight derivative
identity. A Lean adapter should prove this formula first, before attempting
the general Faà di Bruno assembly.
