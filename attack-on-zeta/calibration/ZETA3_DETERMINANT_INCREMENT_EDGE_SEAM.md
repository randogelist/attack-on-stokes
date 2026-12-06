# Finite determinant quotient and increment edge for the actual roots

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Status

The inverse-matrix Christoffel edge passed on both assigned workers at
`eb5d89e1f9e5a1e9c5839eae8377284dda61b26d`; see
`ZETA3_ASYMPTOTIC_EDGES_DUAL_NATIVE_PASS.json`. Its source is
`OddZetaConditional/Zeta3ChristoffelEdge.lean`.
The determinant-quotient and increment identities in this note are
complete paper arguments and a proposed next finite algebra edge. They
are not claimed to have been compiled or admitted. No asymptotic bridge
is created by this note.

The argument below uses only finite rational matrices and the established
positive definiteness of the cube Cauchy and cube-difference matrices.
It uses no zeta value, error estimate, irrationality premise, or cofinal
residue hypothesis.

## 1. Definitions and indices

Put \(\mu_j=(j+1)^{-3}\), and define

\[
H_n=(\mu_{i+j})_{0\le i,j<n},\qquad D_n=\det H_n,
\]

\[
G_n=(\mu_{i+j}-\mu_{i+j+1})_{0\le i,j<n},\qquad S_n=\det G_n,
\qquad b_n=(\mu_i)_{0\le i<n}.
\]

The empty determinants are \(D_0=S_0=1\). Both \(D_n\) and \(S_n\)
are strictly positive. Let \(r_n\) remain the project's actual
\(\operatorname{determinantRoot}(3,n)\), with \(r_0=0\).

## 2. First prerequisite: the root is a finite Gram quotient

The exact identity is

\[
\boxed{r_n=b_n^{\mathsf T}G_n^{-1}b_n.}\tag{2.1}
\]

To prove it, start from

\[
M_n(X)_{ij}=X-H_{i+j}^{(3)}\quad(0\le i,j\le n).
\]

Change the coefficient basis from \(1,t,\ldots,t^n\) to

\[
1,\quad 1-t,\quad t-t^2,\quad\ldots,\quad t^{n-1}-t^n.
\]

The change-of-basis matrix has determinant \((-1)^n\). Direct harmonic
differences give the transformed Gram matrix

\[
\begin{pmatrix}X&b_n^{\mathsf T}\\ b_n&G_n\end{pmatrix}.
\]

Indeed its upper-left entry is \(X\), its off-diagonal entries are
\(H_{j+1}^{(3)}-H_j^{(3)}=\mu_j\), and its lower-right entries are
\(\mu_{i+j}-\mu_{i+j+1}\). Congruence preserves the determinant
because the square of the basis determinant is 1. Finite elimination
against the invertible block \(G_n\) yields

\[
\det M_n(X)=S_n\bigl(X-b_n^{\mathsf T}G_n^{-1}b_n\bigr).
\]

Since \(S_n\ne0\), the actual determinant's unique rational root is
exactly (2.1). This includes \(n=0\).

## 3. Second prerequisite: a bordered determinant is an ordinary cube determinant

Write the next difference matrix and next moment column as

\[
G_{n+1}=\begin{pmatrix}G_n&g\\g^{\mathsf T}&\gamma\end{pmatrix},
\qquad b_{n+1}=\begin{pmatrix}b_n\\\beta\end{pmatrix},
\]

where

\[
g_i=\mu_{i+n}-\mu_{i+n+1},\quad
\gamma=\mu_{2n}-\mu_{2n+1},\quad\beta=\mu_n.
\]

There is a particularly simple exact determinant:

\[
\boxed{\det\begin{pmatrix}G_n&b_n\\g^{\mathsf T}&\beta\end{pmatrix}
=D_{n+1}.}\tag{3.1}
\]

Start with \(H_{n+1}\), replace its first \(n\) columns by consecutive
differences (column \(j\) minus column \(j+1\)), and take its last
column to be the original column zero. The result is the bordered
matrix in (3.1). The column transformation has determinant 1: expansion
along its last column leaves an \(n\)-by-\(n\) triangular block with
diagonal \(-1\), and the cofactor sign is also \((-1)^n\).

Thus (3.1) needs no orthogonal-polynomial recurrence or integral.

## 4. The exact positive increment

Set

\[
\kappa=\gamma-g^{\mathsf T}G_n^{-1}g,
\qquad \tau=\beta-g^{\mathsf T}G_n^{-1}b_n.
\]

Finite block elimination, followed by (3.1), gives

\[
\kappa=\frac{S_{n+1}}{S_n}>0,
\qquad\tau=\frac{D_{n+1}}{S_n}>0.
\]

For a proof avoiding a packaged block-inverse formula, let
\(u=G_n^{-1}b_n\), \(v=G_n^{-1}g\), \(s=\tau/\kappa\), and
\(w=(u-sv,s)^{\mathsf T}\). Direct multiplication gives

\[
G_{n+1}w=b_{n+1}.
\]

The upper block cancels \(-sg+sg\); the lower block is
\(g^{\mathsf T}u+s\kappa=\beta\). Therefore
\(w=G_{n+1}^{-1}b_{n+1}\). Symmetry of \(G_n^{-1}\) gives
\(b_n^{\mathsf T}v=g^{\mathsf T}u\), and hence

\[
r_{n+1}-r_n=s\tau=\frac{\tau^2}{\kappa}
=\boxed{\frac{D_{n+1}^{\,2}}{S_nS_{n+1}}}>0.\tag{4.1}
\]

All statements hold at every \(n\ge0\), with the empty-block
conventions above. At \(n=0\), they give \(r_1-r_0=1/(7/8)=8/7\).
At \(n=1\), the increment is \(1369/28735\), agreeing with
\(4887/4105-8/7\).

Equivalently, if \(N_n=S_nr_n\), the exact Wronskian is

\[
\boxed{N_{n+1}S_n-N_nS_{n+1}=D_{n+1}^{\,2}.}\tag{4.2}
\]

This supplies a finite recurrence identity for the actual determinant
data. It is not a fixed-coefficient linear recurrence for \(r_n\).

## 5. Relation to primitive denominators

Write \(r_n=u_n/v_n\) in lowest terms, with \(v_n>0\), and define
the positive rational normalization \(a_n=S_n/v_n\). Then
\(S_n=a_nv_n\), \(N_n=a_nu_n\), so (4.2) is exactly

\[
\boxed{u_{n+1}v_n-u_nv_{n+1}
=\frac{D_{n+1}^{\,2}}{a_na_{n+1}}\in\mathbb Z_{>0}.}\tag{5.1}
\]

Thus cancellation is concentrated in an explicit normalization factor.
Real growth or decay of \(D_n,S_n\) does not by itself control the
rational height of \(a_n\), and therefore does not bound \(v_n\).
A denominator bridge must supply that missing arithmetic information.

For comparison, combining an admitted error enclosure with strict
increments would give the elementary quantitative bound

\[
0<r_{n+1}-r_n<\frac8{n^5}\quad(n\ge1),
\qquad v_nv_{n+1}>\frac{n^5}{8}.
\]

The first follows from
\(\delta_n<1/[n^2(n+1)^2]\) and
\(\delta_{n+1}>1/[(n+2)^2(n+3)^2]\). Cross multiplication reduces the
upper comparison with \(8/n^5\) to positivity of

\[
60n^5+404n^4+1116n^3+1544n^2+1056n+288.
\]

The second then follows because the left numerator in (5.1) is a
positive integer. This is a lower bound for neighbouring primitive
denominators; it does not supply the upper bound needed for small
integer linear forms. This paragraph describes a later bridge, not
an additional compiled edge.

## 6. Exact scope of subsequent asymptotic bridges

The independently prepared Christoffel edge proves, for arbitrary
\(X>r_n\),

\[
M_n(X)^{-1}\mathbf1=\frac{c_n}{X-r_n},\qquad
\mathbf1^{\mathsf T}M_n(X)^{-1}\mathbf1=\frac1{X-r_n}.
\]

After the separate actual-error and generic-limit edges are admitted,
these statements can be connected at \(X=\zeta(3)\). The intended
consequence is \(K_n(1,1)/n^4\to1\), where the kernel is for the
moment matrix of \(\mu(dt)=\nu(dt)/(1-t)\). Its degree range is
\(0,\ldots,n\). The ordinary cube-orthogonal polynomials instead use
\(\nu(dt)=(\log t)^2dt/2\); these are different Gram matrices.

The relation \(n^4\delta_n\to1\) implies a doubling or block-increment
asymptotic. It does **not** by itself imply
\(n^5(r_{n+1}-r_n)\to4\). Differencing an asymptotic with an
uncontrolled remainder can change its order. A pointwise increment
limit would require an additional regularity estimate, or a separately
proved sufficiently precise asymptotic for the determinant quotient
in (4.1).
