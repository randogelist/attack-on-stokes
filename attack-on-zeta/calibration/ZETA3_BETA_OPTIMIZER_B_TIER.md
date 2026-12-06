# Zeta(3): a recursive finite beta optimizer

Status: B-Tier finite derivation and dual native analytic work pass.
Workers 3 and 4 both built the complete integration at source
`546af6e9f3321f79d996a0de4e71e41eded00e26`, including the all-order beta
admission and strict enclosure. See
[the exact dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).
Arithmetic cofinality remains unproved; final certification is separate.

The purpose is to construct the finite beta admission in
[the dual route](ZETA3_DUAL_ADMISSION_B_TIER.md) without a Jacobi library,
an imported irrationality theorem, or factorial-sum normalization.

## 1. Recursive polynomial remainder

For n>=0 set

\[
a_n=(n+1)(n+2),\quad \gamma_n=a_n+1,\quad
Q_n(z)=\prod_{i=0}^n(z+i),\quad
P_n(z)=\prod_{j=1}^{n+2}(z-j).
\]

Define the remainder by a finite recurrence:

\[
N_0(z)=2,
\qquad
\boxed{N_{n+1}(z)=(z-(n+3))N_n(z)+2(n+2)^3Q_n(z).}
\]

Then

\[
\boxed{P_n(z)=(z-\gamma_n)Q_n(z)+N_n(z).}
\]

The base case is z^2-3z+2=(z-3)z+2. For the induction, use
P_{n+1}=(z-(n+3))P_n and Q_{n+1}=(z+n+1)Q_n. The coefficient of Q_n
remaining after subtraction is the constant

\[
(z-(n+3))(z-\gamma_n)-(z-\gamma_{n+1})(z+n+1)=2(n+2)^3.
\]

Thus only a ring identity is required at the induction step.

The same recurrence gives deg(N_n)<=n. If ell_n is its degree-n
coefficient, monicity of Q_n gives

\[
\ell_0=2,\qquad \ell_{n+1}=\ell_n+2(n+2)^3.
\]

Since

\[
\frac{a_{n+1}^2-a_n^2}{2}=2(n+2)^3,
\]

induction proves the exact normalization constant

\[
\boxed{[z^n]N_n(z)=a_n^2/2.}
\]

## 2. Interpolation gives residues and normalization

The n+1 nodes -i (0<=i<=n) are distinct. Their nodal polynomial is Q_n.
For any polynomial N of degree at most n, finite interpolation gives

\[
N(z)=\sum_{i=0}^n
\frac{N(-i)}{Q_n'(-i)}\prod_{\substack{0\le j\le n\\j\ne i}}(z+j).
\]

Both sides have degree at most n and agree at every node, which proves
the identity. Comparing the leading coefficients gives

\[
\sum_{i=0}^n\frac{N_n(-i)}{Q_n'(-i)}=a_n^2/2.
\]

Put lambda_n=1/a_n^2 and define rational coefficients

\[
\boxed{d_i=2\lambda_n\frac{N_n(-i)}{Q_n'(-i)}.}
\]

Then sum(d_i)=1. Division of the interpolation identity by Q_n(z), away
from its nodes, gives the exact partial-fraction identity

\[
\sum_{i=0}^n\frac{d_i}{z+i}
=2\lambda_n\frac{N_n(z)}{Q_n(z)}.
\]

The coefficients can equivalently be written

\[
d_i=2\lambda_n(-1)^{n-i}
\frac{(n+i+2)!}{(i!)^2(n-i)!}.
\]

The recursive/interpolation construction avoids needing that factorial
formula in the proof of normalization or the matrix identity.

## 3. Every beta row has the same value

For j=0,...,n, both j+1 and j+2 are roots of P_n and are not roots of Q_n.
The polynomial remainder identity therefore gives

\[
\frac{N_n(j+1)}{Q_n(j+1)}=\gamma_n-j-1,
\quad
\frac{N_n(j+2)}{Q_n(j+2)}=\gamma_n-j-2.
\]

Subtract the two partial-fraction evaluations. Since

\[
\frac1{i+j+1}-\frac1{i+j+2}
=\frac1{(i+j+1)(i+j+2)},
\]

we obtain

\[
\boxed{B_{n+1}d=\lambda_n\mathbf1,\qquad \sum_i d_i=1,}
\]

where B_m(i,j)=1/[2(i+j+1)(i+j+2)] in dimension m.

## 4. The finite dual certificate and the upper test vector

Positive definiteness of B_{n+1} is already supplied by finite Cauchy/Schur
algebra. If alpha=sum(u_i) and w=u-alpha*d, the kernel identity gives

\[
u^{\mathsf T}B_{n+1}u
=\alpha^2\lambda_n+w^{\mathsf T}B_{n+1}w.
\]

Consequently

\[
\boxed{B_{n+1}-\lambda_n J\succeq0,}
\qquad
\boxed{\min_{\sum u_i=1}u^{\mathsf T}B_{n+1}u=\lambda_n.}
\]

For determinant order n>=1, use this lower certificate in dimension n+1
and the optimizer of order n-1 in dimension n. The latter has energy
lambda_{n-1}=1/[n^2(n+1)^2]. These are precisely the two components of
AllOrderBetaAdmission. The analytic transfer then yields

\[
\boxed{
\frac1{(n+1)^2(n+2)^2}<\zeta(3)-r_n<\frac1{n^2(n+1)^2}.
}
\]

No cofinal integer check follows solely from this finite optimizer.

## 5. Formal and native scope

The new source implements all finite steps above:

| Source | Constructed conclusion |
|---|---|
| Zeta3BetaOptimizer.lean | Recursive polynomial identity, degree bound, exact top coefficient, interpolation residues, normalization, adjacent Cauchy evaluations, and the rational beta optimizer at every order |
| Zeta3BetaMinimum.lean | Exact quadratic completion, positive-semidefinite dual slack, normalized minimum, and uniqueness from the constructed vector equations |
| Zeta3BetaAdmission.lean | AllOrderBetaAdmission, the actual strict determinant enclosure, its matrix interval, and an irrationality receiver with only CofinalShiftedCertificate as input |

The optimizer exports beta_optimizer_exists n with no research hypothesis.
The completion module's vector normalization and kernel inputs are supplied
by that export. The integration uses consecutive orders n and n-1 and
proves strictDeterminantEnclosure without an enclosure or beta-admission
argument. The final irrationality receiver remains conditional on the
independent arithmetic proposition CofinalShiftedCertificate.

Independent static reviews checked the recurrence and interpolation APIs,
the completion and strict minimum, the rational-to-real row casts, and the
successor-index enclosure assembly against the pinned source. A sign in the
polynomial evaluation step was corrected during that review. These are
source reviews, not native elaboration results.

The preceding dual batch's worker-10 run built MomentQuadratic,
FiniteEnclosure, DualAdmission, and MomentSeries at source
d2a3b2d70e69746d49352e113633c5dc12ce8b18. Both worker-10 and worker-11
targets finished with exit 1 in the shared RationalInterval module;
worker 10 also reported the old finite certificate seed's normalization.
The exact observations are retained in
[ZETA3_DUAL_NATIVE_R1.json](ZETA3_DUAL_NATIVE_R1.json).

The first beta batch at source 661db60e1637170db9b9af703d0451f5eb1eb8a8
built Zeta3BetaMinimum on worker 10 and Zeta3RationalInterval on both
workers 10 and 11. Both integration targets finished with build exit 1.
The remaining diagnostics concerned explicit polynomial constants and
rational-to-real row casts in BetaOptimizer, two redundant seed tactics,
and two arithmetic elaboration steps in DualCertificate. See
[ZETA3_BETA_NATIVE_R1.json](ZETA3_BETA_NATIVE_R1.json).

The subsequent dual submission used workers 3 and 4 for the complete
Zeta3AnalyticWorkCheck target at source
`546af6e9f3321f79d996a0de4e71e41eded00e26`. Both finished with build exit 0
in run `47653416540`, attempt 1. Its diagnostics report only `propext`,
`Classical.choice`, and `Quot.sound` for each of the five inspected
declarations. The receiver's explicit `CofinalShiftedCertificate` argument
remains present in its type. Exact requests, terminal events, twelve actual
module builds per worker, and dependency outputs are recorded in
[ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).
This establishes the analytic native work pass at that exact revision.
Independent arithmetic cofinality and final certification remain separate.

## 6. Why the analytic admission alone cannot force cofinality

The following finite rational countermodel has been independently checked
on paper. It isolates the information still needed from the reciprocal
cubes; it is not asserted to satisfy their annihilation equations.

Put

\[
b_s=\frac1{2(s+1)(s+2)},\qquad
t_s=2b_s-b_{s+1}=\frac{s+5}{2(s+1)(s+2)(s+3)}.
\]

These are moments of the positive polynomial weight
(1-t)(2-t)/2 on [0,1], with rational mass x=t_0=5/12. In any finite
dimension let B_s=(b_{i+j+s}), T_s=(t_{i+j+s}), and
C_a=((i+j+a)^(-1)). Direct rational identities give

\[
T_0-B_0=C_1\odot C_2\odot C_3\succ0,
\]
\[
B_0-T_2=C_1\odot C_2\odot C_3
+3C_2\odot C_3\odot C_4\odot C_5\succ0.
\]

The strictness follows from finite Cauchy positivity and the Schur product
theorem. Thus this rational moment model has the same strict beta sandwich.

In dimension n+1 set h_s=x-t_s and M_n(X)=(X-h_{i+j}). The positive
definite rational matrix T_0 is invertible, and
s_n=1^T T_0^(-1)1 is a positive rational number. The finite determinant
identity gives

\[
\det M_n(X)=\det T_0\,[1+(X-x)s_n],\qquad
\widetilde r_n=x-s_n^{-1}.
\]

Its normalized minimum is x-tilde(r_n)=s_n^(-1). The beta optimizer and
the same zero-prefix argument therefore give, for every n>=1,

\[
\frac1{(n+1)^2(n+2)^2}
<\frac5{12}-\widetilde r_n
<\frac1{n^2(n+1)^2}.
\]

Nevertheless k!*(5/12) is an integer for every k>=4. Every sound shifted
interval certificate must then fail, for every order n. This example
matches the strict matrix comparisons, rational affine determinant roots,
exact normalized minima, and sharp n^-4 bounds. Its moment increments
are different from the reciprocal cubes. Consequently an independent
cofinality proof must use additional information about the actual zeta
roots; those analytic conclusions by themselves cannot provide it.
