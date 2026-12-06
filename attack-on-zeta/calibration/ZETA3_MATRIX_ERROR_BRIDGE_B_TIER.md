# Zeta(3): an integral-free matrix bridge to the all-order error bounds

Status: **B-Tier derivation with a dual native analytic work pass.**
The finite minimum, actual scalar series and limiting comparisons, and
enclosure transfer have proof bodies. The new recursive finite beta
optimizer and its integration now supply the all-order enclosure in source.
Workers 3 and 4 both built the complete analytic integration at source
`546af6e9f3321f79d996a0de4e71e41eded00e26`; see
[the exact dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).
This paper note claims no final certification. Arithmetic cofinality
remains unproved independently in this route.

The purpose is to connect the already prepared rational annihilator and
positive-definite Cauchy-matrix algebra to the actual zeta value and the
all-order determinant enclosure. The bridge uses convergent reciprocal-cube
series and finite rational functions. It requires no logarithmic integral,
Jacobi-library normalization, irrationality assumption, or prime-phase
cancellation.

## 1. Objects and exact source correspondence

Write

\[
x=\zeta(3)=\sum_{\ell=1}^{\infty}\ell^{-3},\qquad
h_s=\sum_{\ell=1}^{s}\ell^{-3},\qquad h_0=0,
\]
\[
M_n(X)=(X-h_{i+j})_{0\le i,j\le n},\qquad
T_n=M_n(x),\qquad r_n=\operatorname{determinantRoot}(3,n).
\]

Rational quantities are embedded in the reals whenever they occur in a
real matrix identity. For a real symmetric matrix \(A\), put
\(Q_A(u)=u^{\mathsf T}Au\). The notation \(A\succeq B\) means that
\(A-B\) is positive semidefinite; \(A\succ B\) means positive definite.
These are inequalities of quadratic forms, not entrywise inequalities.

Let \(c=c^{(n)}\in\mathbb Q^{n+1}\) be the canonical normalized
reciprocal-cube annihilator:

\[
\sum_{i=0}^{n}c_i=1,\qquad
\sum_{i=0}^{n}\frac{c_i}{(i+j+1)^3}=0
\quad(0\le j<n).
\]

The existing finite argument identifies its candidate with \(r_n\) and
gives \(M_n(r_n)c=0\). The relevant prepared sources are:

| Source | Reused statement or construction |
|---|---|
| [Zeta3ReciprocalCubes.lean](../OddZetaConditional/Zeta3ReciprocalCubes.lean) | Normalized annihilator, harmonic telescoping, moment-matrix kernel |
| [Zeta3AffineDeterminant.lean](../OddZetaConditional/Zeta3AffineDeterminant.lean) | Affine determinant and exact slope |
| [Zeta3CauchyPositivity.lean](../OddZetaConditional/Zeta3CauchyPositivity.lean) | Shifted Cauchy positivity, Hadamard products, positive cube-difference matrix |
| [Zeta3DeterminantAlgebra.lean](../OddZetaConditional/Zeta3DeterminantAlgebra.lean) | Positive slope and candidate equal to the existing determinant root |
| [Zeta3AnnihilatorExistence.lean](../OddZetaConditional/Zeta3AnnihilatorExistence.lean) | Existence, uniqueness, and canonical rational coefficients at every order |
| [Zeta3FiniteEnclosure.lean](../OddZetaConditional/Zeta3FiniteEnclosure.lean) | zeta3_real_tsum, identifying the series with Mathlib's actual oddZeta 1 |

This table describes source dependencies, not native acceptance evidence.

## 2. Exact completion of the quadratic form

Let \(D_n\) be the \((n+1)\)-by-\(n\) matrix whose column \(j\) is
\(e_j-e_{j+1}\). Put

\[
(G_n)_{ij}=\frac1{(i+j+1)^3}-\frac1{(i+j+2)^3},
\qquad 0\le i,j<n.
\]

The first identity is finite and holds for every real \(X\):

\[
\boxed{M_n(X)c=(X-r_n)\mathbf1.}
\tag{2.1}
\]

Indeed, \(M_n(X)-M_n(r_n)=(X-r_n)\mathbf1\mathbf1^{\mathsf T}\);
multiply by \(c\), using its normalization and kernel identity.
Consequently

\[
Q_{M_n(X)}(c)=X-r_n.
\tag{2.2}
\]

The sign in the difference matrix is fixed by

\[
\begin{aligned}
(D_n^{\mathsf T}M_n(X)D_n)_{ij}
&=-h_{i+j}+2h_{i+j+1}-h_{i+j+2}\\
&=\frac1{(i+j+1)^3}-\frac1{(i+j+2)^3}.
\end{aligned}
\]

Thus

\[
\boxed{D_n^{\mathsf T}M_n(X)D_n=G_n,}
\tag{2.3}
\]

independently of \(X\).

For any \(u\in\mathbb R^{n+1}\), define

\[
\alpha=\sum_{i=0}^{n}u_i,\qquad
w=u-\alpha c,\qquad
q_j=\sum_{i=0}^{j}w_i\quad(0\le j<n).
\]

Then \(\sum w_i=0\) and \(w=D_nq\): for \(n\ge1\) its coordinates
are \(w_0=q_0\), \(w_i=q_i-q_{i-1}\) for \(0<i<n\), and
\(w_n=-q_{n-1}\). For \(n=0\), \(q\) is empty and \(w=0\).
Symmetry and (2.1) give

\[
c^{\mathsf T}M_n(X)w=(X-r_n)\sum_iw_i=0.
\]

Expanding \(u=\alpha c+D_nq\) proves

\[
\boxed{
Q_{M_n(X)}(u)=\alpha^2(X-r_n)+q^{\mathsf T}G_nq.
}
\tag{2.4}
\]

The prepared Cauchy/Hadamard argument proves \(G_n\) positive definite.
Therefore, on the affine hyperplane \(\sum_i u_i=1\),
\(Q_{M_n(X)}(u)\ge X-r_n\), with equality exactly when \(u=c\).
The equality assertion includes \(n=0\), when that hyperplane consists
of its single normalized vector. At the actual zeta value,

\[
\boxed{
T_nc=(x-r_n)\mathbf1,\qquad
x-r_n=\min_{\sum_i u_i=1}u^{\mathsf T}T_nu.
}
\tag{2.5}
\]

The minimum identity is finite algebra once \(x\) is chosen; no
positivity assertion about the actual zeta moment matrix was assumed.

## 3. Cauchy matrices and convergence of the actual moments

For a fixed dimension \(m\ge1\) and a real \(a>0\), define

\[
C_a=\left(\frac1{i+j+a}\right)_{0\le i,j<m}.
\]

Write \(A\odot B\) for the entrywise product and
\(A^{\odot k}\) for its \(k\)-fold power. Each \(C_a\) is positive
definite: it is the Cauchy matrix on the distinct positive nodes
\(y_i=i+a/2\). The prepared proof is algebraic. With \(s=y_0\), its
induction step for arbitrary real \(u_i\) is

\[
\sum_{i,j}\frac{u_i u_j}{y_i+y_j}
=
\frac{\left(u_0+2s\sum_{i>0}\frac{u_i}{s+y_i}\right)^2}{2s}
+
\sum_{i,j>0}\frac{v_i v_j}{y_i+y_j},
\qquad
v_i=\frac{y_i-s}{y_i+s}u_i.
\]

The nonzero diagonal factors \( (y_i-s)/(y_i+s) \) preserve
nonzeroness on the tail, proving strict positivity by induction.
The Schur product theorem then makes every Hadamard product used below
positive definite.

For any integer shift \(s\ge0\), let

\[
T^{[s]}=\bigl(x-h_{i+j+s}\bigr)_{0\le i,j<m}.
\]

The absolutely convergent scalar series gives

\[
\boxed{T^{[s]}=\sum_{r=s+1}^{\infty}C_r^{\odot3}.}
\tag{3.1}
\]

For a fixed vector \(u\), put \(L(u)=\sum_i|u_i|\). Then

\[
\left|u^{\mathsf T}C_r^{\odot3}u\right|
\le \frac{L(u)^2}{r^3}.
\tag{3.2}
\]

This summable majorant justifies every interchange of finite coordinate
sums with the infinite series. In particular,

\[
u^{\mathsf T}T^{[s]}u
=\sum_{r=s+1}^{\infty}u^{\mathsf T}C_r^{\odot3}u.
\]

It also proves \(T^{[s]}\succ0\): all summands are nonnegative, and
the first summand is positive for every nonzero \(u\).
For the telescoping limits below,

\[
\left|u^{\mathsf T}C_R^{\odot2}u\right|
\le L(u)^2/R^2\longrightarrow0.
\tag{3.3}
\]

Thus formalization needs only scalar summability, finite-sum
interchange, and scalar limits; matrix-valued infinite sums can be
avoided.

## 4. Two matrix inequalities from exact Hadamard identities

Fix \(a>0\), and abbreviate \(A=C_a\), \(J=C_{a+1}\).
The scalar relation \(1/t-1/(t+1)=1/[t(t+1)]\) gives
\(A-J=A\odot J\). Two further exact identities are

\[
\boxed{
A^{\odot3}-\frac12(A^{\odot2}-J^{\odot2})
=\frac32 A^{\odot2}\odot J^{\odot2}
+A^{\odot3}\odot J^{\odot2},
}
\tag{4.1}
\]

\[
\boxed{
\frac12(A^{\odot2}-J^{\odot2})-J^{\odot3}
=\frac32 A\odot J^{\odot3}
+\frac12 A^{\odot2}\odot J^{\odot3}.
}
\tag{4.2}
\]

For an entry with \(t=i+j+a>0\), the two remainders are respectively

\[
\frac{3t+2}{2t^3(t+1)^2},
\qquad
\frac{3t+1}{2t^2(t+1)^3}.
\]

The Hadamard decompositions prove that the *matrices* of these
remainders are positive definite. Entrywise positivity alone would
not justify a quadratic-form comparison, since annihilator
coefficients may have either sign.

Summing (4.1) for \(a=1,\ldots,N\) gives

\[
\sum_{r=1}^{N}C_r^{\odot3}
\succeq\frac12(C_1^{\odot2}-C_{N+1}^{\odot2}).
\]

Passing to scalar limits (3.1)--(3.3), for each vector, yields

\[
T^{[0]}\succeq\frac12 C_1^{\odot2}.
\tag{4.3}
\]

Similarly, summing (4.2) for \(a=2,\ldots,N+1\) gives

\[
\sum_{r=3}^{N+2}C_r^{\odot3}
\preceq\frac12(C_2^{\odot2}-C_{N+2}^{\odot2}),
\]

hence

\[
T^{[2]}\preceq\frac12 C_2^{\odot2}.
\tag{4.4}
\]

Define the rational comparison matrix

\[
B=\frac12 C_1\odot C_2,\qquad
B_{ij}=\frac1{2(i+j+1)(i+j+2)}.
\tag{4.5}
\]

It is positive definite by the Schur product theorem. Moreover,

\[
\frac12C_1^{\odot2}-B
=\frac12 C_1^{\odot2}\odot C_2\succ0,
\]
\[
B-\frac12C_2^{\odot2}
=\frac12 C_1\odot C_2^{\odot2}\succ0.
\]

Combining these strict finite inequalities with (4.3)--(4.4) gives

\[
\boxed{T^{[0]}\succ B\succ T^{[2]}.}
\tag{4.6}
\]

The limiting inequalities were only asserted non-strictly. Strictness
comes from the separate fixed positive-definite Hadamard products,
not from an unsupported preservation of strictness under limits.

## 5. Exact finite minimum for the beta comparison matrix

Let \(B_n\) denote (4.5) in dimension \(n+1\). Its usual
interpretation is the moment matrix for the weight \((1-t)/2\);
the proof below needs only rational polynomials and matrix positivity.

Put

\[
a=(n+1)(n+2),\qquad
\lambda_n=a^{-2},\qquad \gamma=a+1,
\]
\[
Q(z)=\prod_{i=0}^{n}(z+i),\qquad
P(z)=\prod_{r=1}^{n+2}(z-r).
\]

Polynomial division gives

\[
P(z)=(z-\gamma)Q(z)+N(z),\qquad \deg N\le n,
\tag{5.1}
\]

and the coefficient of \(z^n\) in \(N\) is \(a^2/2\).
Here is a finite check of that coefficient. Let

\[
S=\sum_{r=1}^{n+2}r,\qquad T=\sum_{i=0}^{n}i.
\]

Then \(S+T=\gamma\). Using second elementary symmetric
coefficients of \(P\) and \(Q\), the coefficient in question is

\[
\begin{aligned}
\frac12\left(S^2-\sum_{r=1}^{n+2}r^2\right)
-\frac12\left(T^2-\sum_{i=0}^{n}i^2\right)
+\gamma T
&=\frac12\left(\gamma^2-(n+1)^2-(n+2)^2\right)\\
&=\frac12\left((a+1)^2-(2a+1)\right)=\frac{a^2}{2}.
\end{aligned}
\tag{5.2}
\]

For \(n=0\), (5.1) reads
\(z^2-3z+2=(z-3)z+2\), giving the same conclusion directly.

Define the proper rational function

\[
R(z)=2\lambda_n\frac{N(z)}{Q(z)}
=2\lambda_n\left(\frac{P(z)}{Q(z)}-z+\gamma\right).
\tag{5.3}
\]

Its partial fractions, at the distinct poles \(-i\), are

\[
R(z)=\sum_{i=0}^{n}\frac{d_i}{z+i},
\qquad
\boxed{
d_i=2\lambda_n(-1)^{n-i}
\frac{(n+i+2)!}{(i!)^2(n-i)!}.
}
\tag{5.4}
\]

Indeed, \(d_i=2\lambda_n P(-i)/Q'(-i)\), with

\[
P(-i)=(-1)^{n+2}\frac{(n+i+2)!}{i!},
\qquad
Q'(-i)=(-1)^i i!(n-i)!.
\]

For a fully polynomial proof of the partial fractions, multiply (5.4)
by \(Q\). Both sides have degree at most \(n\) and agree at the
\(n+1\) distinct values \(-i\), so they are equal.
Each polynomial \(Q(z)/(z+i)\) is monic of degree \(n\).
Comparing the coefficients of \(z^n\) and using (5.2) therefore gives

\[
\boxed{\sum_{i=0}^{n}d_i=2\lambda_n(a^2/2)=1.}
\tag{5.5}
\]

For \(j=0,\ldots,n\), both \(j+1\) and \(j+2\) are roots of
\(P\), and neither is a root of \(Q\). Hence
\(R(j+1)-R(j+2)=2\lambda_n\). Taking partial fractions gives

\[
\begin{aligned}
(B_nd)_j
&=\frac12\sum_{i=0}^{n}d_i
\left(\frac1{i+j+1}-\frac1{i+j+2}\right)\\
&=\frac12\bigl(R(j+1)-R(j+2)\bigr)=\lambda_n.
\end{aligned}
\tag{5.6}
\]

For any real vector \(u\) with sum one, symmetry, (5.5), and (5.6)
give the exact completion

\[
\boxed{
u^{\mathsf T}B_nu
=\lambda_n+(u-d)^{\mathsf T}B_n(u-d).
}
\tag{5.7}
\]

Since \(B_n\succ0\),

\[
\boxed{
\min_{\sum_i u_i=1}u^{\mathsf T}B_nu
=\frac1{[(n+1)(n+2)]^2},
}
\tag{5.8}
\]

with unique minimizer (5.4). This finishes the exact finite
beta/Jacobi minimum on paper; no external polynomial norm formula
remains a premise. Its Lean implementation remains a separate task.
At \(n=0\), the formulas give \(d=(1)\) and \(B_0=(1/4)\).
At \(n=1\), they give \(d=(-1/3,4/3)\), confirming the sign and
normalization.

The vector \(d\) minimizes the comparison form \(B_n\); it is distinct
from the actual reciprocal-cube annihilator \(c\), which minimizes
\(T_n\). For example, at \(n=1\) the actual vector is
\(c=(-1/7,8/7)\). The original coefficients \(c\) and determinant roots
\(r_n\) are not replaced by the comparison construction.

## 6. Consequence for the actual determinant error

For the lower bound, take the normalized actual annihilator \(c^{(n)}\).
It is nonzero because its coordinates sum to one. Equations
(2.5), (4.6), and (5.8) give

\[
x-r_n
=(c^{(n)})^{\mathsf T}T_nc^{(n)}
>(c^{(n)})^{\mathsf T}B_nc^{(n)}
\ge\frac1{[(n+1)(n+2)]^2}.
\tag{6.1}
\]

This holds for every \(n\ge0\).

For \(n\ge1\), take the comparison minimizer \(d^{(n-1)}\) in
dimension \(n\), and insert a zero as its first coordinate:

\[
v=(0,d^{(n-1)}_0,\ldots,d^{(n-1)}_{n-1}).
\]

Its sum is one. The two index shifts in the quadratic form give
exactly the moment matrix \(T^{[2]}\) in dimension \(n\):

\[
v^{\mathsf T}T_nv
=(d^{(n-1)})^{\mathsf T}T^{[2]}d^{(n-1)}.
\]

Using minimality of the actual annihilator and then the second strict
comparison in (4.6),

\[
\begin{aligned}
x-r_n
&\le v^{\mathsf T}T_nv\\
&<(d^{(n-1)})^{\mathsf T}B_{n-1}d^{(n-1)}
=\frac1{[n(n+1)]^2}.
\end{aligned}
\tag{6.2}
\]

Thus the paper argument proves the stronger strict enclosure

\[
\boxed{
\frac1{[(n+1)(n+2)]^2}
<\zeta(3)-r_n
<\frac1{[n(n+1)]^2}
\qquad(n\ge1).
}
\tag{6.3}
\]

It supplies the mathematical content of
Zeta3DeterminantCertificate.DeterminantEnclosure, whose formal
interface asks only for \(r_n<x\) and the non-strict upper bound.
It also implies \(n^4(x-r_n)\longrightarrow1\).

## 7. Formal statements and the remaining boundary

The current source implements the following parts. The complete integration
passed on both assigned native workers at `546af6e9`; the table also retains
the earlier observation for the unchanged CauchyComparison module.

| Target | Exact content | Source status |
|---|---|---|
| Real moment-kernel shift | \(M_n(X)c=(X-r_n)\mathbf1\) for every real \(X\) | Built on E3/E4 at 546af6e9: Zeta3MomentQuadratic |
| Finite energy completion | Formula (2.4), with a constructive adjacent-difference representation of the centered vector | Built on E3/E4 at 546af6e9: Zeta3MomentQuadratic |
| Unique normalized minimum | Formula (2.5), with equality only at \(c\) | Built on E3/E4 at 546af6e9: Zeta3MomentQuadratic |
| Shifted reciprocal-cube series | Formula (3.1), justified by finite linearity and entrywise HasSum | Built on E3/E4 at 546af6e9: Zeta3MomentSeries |
| Two positive remainder factorizations | Formulas (4.1)--(4.2) and finite telescoping comparisons | Module built at 24e78b35: Zeta3CauchyComparison |
| Strict comparison matrices | \(T^{[0]}\succ B\succ T^{[2]}\) | Built on E3/E4 at 546af6e9: Zeta3MomentSeries |
| Finite rational beta optimizer | Equivalent recursive/interpolation construction, with the same exact normalized beta-kernel equation | Built on E3/E4 at 546af6e9: Zeta3BetaOptimizer.beta_optimizer_exists |
| Exact comparison minimum | Formula (5.7), hence (5.8) | Built on E3/E4 at 546af6e9: Zeta3BetaMinimum |
| Actual all-order enclosure | Formula (6.3), then the existing enclosure interface | Built on E3/E4 at 546af6e9: Zeta3BetaAdmission.strictDeterminantEnclosure, with no analytic input |

The first three targets use finite linear algebra over real casts of the
existing rational objects. The comparison work now supplies the scalar
series and telescoping limits, with strictness from the fixed finite gaps.
The beta optimizer now has a recursive polynomial construction and finite
interpolation proof; see [the optimizer record](ZETA3_BETA_OPTIMIZER_B_TIER.md).
The complete native work target was Zeta3AnalyticWorkCheck on workers 3 and
4. See [the dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json) for exact
evidence and [the dual admission record](ZETA3_DUAL_ADMISSION_B_TIER.md)
for the finite beta interface and sharper arithmetic admission.

The source removes the analytic enclosure input from its receiving
theorem. The observed dual native work pass does not prove the independent
irrationality conclusion.
The separate arithmetic proposition

\[
\forall N\ \exists k\ge N\ \exists n\ge1:
\operatorname{shiftedDeterminantCheck}(k,n)=\mathrm{true}
\]

would still need an independent proof. Nothing above establishes
cofinal residue separation, a useful bound on reduced determinant
denominators, or selected-phase cancellation. Finite denominator
exclusions and the all-order approximation error must not be promoted
to that missing arithmetic statement.

Further paper results are recorded in
[the square-energy refinement](ZETA3_SQUARE_ENERGY_REFINEMENT_NOTE.md)
and [the arithmetic investigation](ZETA3_ARITHMETIC_BASELINE_AND_BARRIERS.md).
Their new formulas have not been added as Lean declarations in this pass.
