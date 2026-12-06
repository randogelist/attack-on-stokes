# Zeta(3): exact dual admission and a narrower rational interval

Status: B-Tier derivations with a dual native analytic work pass at source
`546af6e9f3321f79d996a0de4e71e41eded00e26`. Workers 3 and 4 both finished the
complete integration with build exit 0; see
[the exact dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).
The constructed beta admission and strict enclosure have no research
input. Independent irrationality still requires arithmetic cofinality.
This native work pass is separate from final certification.

## 1. The finite moment minimum has an exact matrix dual

Keep the original root r_n=determinantRoot 3 n and set

\[
M_n(X)=(X-H^{(3)}_{i+j})_{0\le i,j\le n},\qquad
J=\mathbf1\mathbf1^{\mathsf T}.
\]

The normalized coefficient vector c_n has coordinate sum one. The finite
completion in Zeta3MomentQuadratic gives

\[
u^{\mathsf T}M_n(X)u
=\alpha^2(X-r_n)+q^{\mathsf T}G_nq,
\quad \alpha=\sum_i u_i,\quad Dq=u-\alpha c_n,
\]

where G_n is positive definite. Consequently

\[
M_n(X)\succeq0\iff r_n\le X,
\qquad M_n(X)\succ0\iff r_n<X.
\]

Since M_n(X)-LJ=M_n(X-L), the exact dual admission is

\[
\boxed{
M_n(X)-LJ\succeq0
\iff L\le X-r_n
\iff \forall u,\ \sum_i u_i=1\Rightarrow L\le u^{\mathsf T}M_n(X)u.
}
\]

The optimal dual level is X-r_n, and its slack matrix kills c_n. Below the
root, c_n itself is a negative direction. Thus the strict interval has the
equivalent two-part matrix description

\[
\boxed{
L<X-r_n<U
\iff M_n(X-L)\succ0
\ \land\ c_n^{\mathsf T}M_n(X-U)c_n<0.
}
\]

These are finite identities for every real X; they do not supply a chosen
numerical enclosure by themselves. Source: Zeta3DualAdmission.lean.

## 2. Transfer finite beta certificates to the actual zeta value

In dimension m, put

\[
T^{[s]}_{ij}=\zeta(3)-H^{(3)}_{i+j+s},\qquad
C_a(i,j)=(i+j+a)^{-1},\qquad B_m=\tfrac12 C_1\odot C_2.
\]

Zeta3MomentSeries now supplies proof bodies for the actual identities

\[
T^{[s]}=\sum_{r=0}^{\infty} C_{s+r+1}^{\odot3},
\qquad T^{[0]}\succ B_m\succ T^{[2]}.
\]

The series is established entrywise and then for arbitrary quadratic forms
by finite linearity. Signed coefficient products cause no order inference.
Summable square-energy differences telescope; their boundary terms tend to
zero. The positive fixed beta gaps supply strictness after the limits.
This also gives positive definiteness of every actual shifted moment matrix,
and hence the source theorem r_n<zeta(3) at every order.

There are now two finite beta certificates sufficient for an interval:

\[
\mathcal B_n(L,U):\quad
B_{n+1}-LJ\succeq0,
\qquad
\exists d\in\mathbb R^n:\ \sum_i d_i=1,\ d^{\mathsf T}B_nd\le U.
\]

The lower certificate is evaluated at c_n. For the upper certificate,
prefix d with zero. This shifts both harmonic indices, giving T^[2] in
dimension n. The exact normalized minimum then gives

\[
\boxed{\mathcal B_n(L,U)\Longrightarrow L<\zeta(3)-r_n<U.}
\]

The matrices are rational, and the paper optimizer in
[the matrix bridge](ZETA3_MATRIX_ERROR_BRIDGE_B_TIER.md) is rational too.
The formal interface permits real test vectors so it can also accept those
rational vectors after casting. It has no zeta-error inequality as an input.
Source: Zeta3AnalyticAdmission.BetaAdmission and its transfer theorem.

## 3. Sharp two-branch integer admission

Let r=U/V, with V>0, and suppose strictly

\[
r+1/S<x<r+1/T,\qquad 0<T<S.
\]

For F>0 write FU=bV+R with 0<=R<V. Under the budget F<=T,
either one of the following integer inequalities suffices:

\[
\boxed{TR+FV\le TV\quad\text{or}\quad SV\le SR+FV.}
\]

The first puts Fx strictly between b and b+1. The second puts it strictly
between b+1 and b+2. Both arithmetic equalities are accepted because the
analytic enclosure is strict on both sides. Under valid parameters,
rejection is exactly the open band

\[
\boxed{1-F/T<R/V<1-F/S.}
\]

The checker rejects nonpositive parameters, T>=S, and a failed budget.
For S=(n+1)^2(n+2)^2, T=n^2(n+1)^2 and F=n=k!, all guards are automatic.
Source: Zeta3DualCertificate.lean. Its cofinal receivers leave both the
strict enclosure and occurrence of passing actual residues explicit.

## 4. Full shifted admission: uncertainty of order n^-5

The budget F<=T is unnecessary when the remainder is taken at the actual
lower endpoint of the refined interval. Put

\[
\widetilde r=r+1/S=\frac{US+V}{VS},\qquad
W=1/T-1/S=\frac{S-T}{ST},\qquad
R'=\bigl(F(US+V)\bigr)\bmod(VS).
\]

Then 0<x-tilde(r)<W, and the full interval admission is

\[
\boxed{T R'+FV(S-T)\le STV.}
\]

Indeed this is exactly R'/(VS)+FW<=1. If F*tilde(r)=b'+R'/(VS), it gives
b'<Fx<b'+1. It handles any number of integer crossings relative to the
original F*r; the relevant width is FW. All operations in the check are
integer arithmetic, including a signed numerator U.

For the determinant endpoints,

\[
L_n=\frac1{(n+1)^2(n+2)^2},\qquad U_n=\frac1{n^2(n+1)^2},
\]

the exact identity is

\[
\boxed{U_n-L_n=\frac4{n^2(n+1)(n+2)^2}=O(n^{-5}).}
\]

Thus the same root, shifted by the explicit rational L_n, has a positive
error bounded by an interval of order n^-5 once the strict enclosure is
supplied. This is a new rational interval endpoint, not a redefinition of
determinantRoot. It does not assert an exact asymptotic constant for the
remaining shifted error. Source: Zeta3RationalInterval and the shifted
actual-root facade in Zeta3DualCertificate.

## 5. Constructing the analytic admission; remaining arithmetic input

The prepared combined receiver is

\[
\boxed{
\left[\forall n\ge1,\ \mathcal B_n(L_n,U_n)\right]
\ \land\
\left[\forall N\ \exists k\ge N\ \exists n\ge1:
\operatorname{shiftedDeterminantCheck}(k,n)=\mathrm{true}\right]
\Longrightarrow\operatorname{Irrational}(\zeta(3)).
}
\]

These are AllOrderBetaAdmission and CofinalShiftedCertificate, paired as
IndependentDualAdmission in the original receiving module. The new
[recursive optimizer](ZETA3_BETA_OPTIMIZER_B_TIER.md) constructs the first
proposition in the source that passed the dual native work check. Zeta3BetaOptimizer gives rational
normalized vectors at every order; Zeta3BetaMinimum proves their exact
finite minimum; Zeta3BetaAdmission supplies the two certificates and
strictDeterminantEnclosure with no analytic hypothesis.

The new receiver Zeta3BetaAdmission.ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE
therefore has only CofinalShiftedCertificate as its explicit research input.
The cofinal arithmetic admission still needs an independent mathematical
proof. The dual native pass does not supply that mathematical input.

With a supplied enclosure and freely chosen n, cofinal success is equivalent
to irrationality on paper. In the reverse direction, irrationality makes
each fixed k!*x nonintegral; convergence of the refined rational intervals
then eventually puts their scaled endpoints in its same integer cell.
This reverse implication assumes the desired irrationality and therefore
does not close the independent route. A narrow or vanishing rejection
band does not force the selected actual residues to avoid it cofinally.

## 6. Native work scope and retained evidence

The prior worker-3 attempt at source
24e78b35223f73feb2b004615dc0d52d231a3e64 finished with build exit 1.
It did build ReciprocalCubes, CauchyComparison, AffineDeterminant,
DeterminantAlgebra, and AnnihilatorExistence. The new diagnostics were in
FiniteEnclosure, DeterminantCertificate, and MomentQuadratic. Their scoped
repairs preserve the theorem statements. See
[the exact r3 observation](ZETA3_FINITE_NATIVE_R3.json).

The earlier dual batch had separate user-assigned targets:

| Worker | Target | Scope |
|---|---|---|
| leaner-e-10 | +OddZetaConditional.Zeta3AnalyticAdmission:leanArts | Actual series and matrix duality, finite beta transfer, combined conditional receiver, and repaired finite-progress integration |
| leaner-e-11 | +OddZetaConditional.Zeta3DualCertificate:leanArts | Sharp two-branch and full shifted integer admission, exact failure band, actual-root/cofinal receivers |

Both used package attack-on-zeta with its unchanged Lean 4.33.0 and pinned
Mathlib db584cd6d46c92f209a44c0f1c829460d327499d. At source
d2a3b2d70e69746d49352e113633c5dc12ce8b18, worker 10 built
MomentQuadratic, FiniteEnclosure, DualAdmission, and MomentSeries. Both
targets finished with build exit 1: the shared RationalInterval module
used two unavailable multiplication interfaces; worker 10 also reported
that the old seed's rational numerator and denominator did not reduce.
The exact request/run/attempt/worker observations are retained in
[ZETA3_DUAL_NATIVE_R1.json](ZETA3_DUAL_NATIVE_R1.json).

The first beta batch added the optimizer and its completion, built
BetaMinimum and RationalInterval, and exposed further scoped elaboration
errors; see [its exact receipt](ZETA3_BETA_NATIVE_R1.json). After their repair,
workers 3 and 4 both built the complete Zeta3AnalyticWorkCheck target at
`546af6e9f3321f79d996a0de4e71e41eded00e26` with exit 0. The final receiving
theorem still explicitly takes CofinalShiftedCertificate. The exact
request/run/attempt/worker observations and theorem-dependency diagnostics
are retained in [the successful dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).
See [the closure record](ZETA3_CLOSURE_WORK_B_TIER.md) for the current boundary
and [the arithmetic investigation](ZETA3_ARITHMETIC_BASELINE_AND_BARRIERS.md)
for the additional finite results and proved limitations. A work pass does
not prove arithmetic cofinality or constitute final certification.
