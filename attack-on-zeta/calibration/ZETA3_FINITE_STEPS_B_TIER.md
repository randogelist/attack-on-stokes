# Finite steps toward the independent zeta(3) proof

Status: B-Tier derivations with a dual native analytic work pass. Workers 3
and 4 both built the complete Zeta3AnalyticWorkCheck integration at source
`546af6e9f3321f79d996a0de4e71e41eded00e26`, including the finite-progress
module and all-order strict enclosure. See
[the exact dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).
The analytic conclusions have no research-provider arguments. The final
irrationality receiver still takes CofinalShiftedCertificate, which remains
unproved independently. No final certification or independent irrationality
closure is claimed.

Base source: attack-on-stokes/main at
a22150fec46ed6e159bd9478f65bd95fa99dd53b. The package keeps Lean 4.33.0
and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

## 1. Remove the affine-determinant input

For every natural weight w and order n, the existing determinant obeys

\[
\Delta_{w,n}(X)=\Delta_{w,n}(0)
+\bigl(\Delta_{w,n}(1)-\Delta_{w,n}(0)\bigr)X.
\]

Subtracting each preceding row from its successor removes X from every
row except the first. Linearity in that remaining row proves the identity.
No nonsingularity assumption is needed.

The source is Zeta3AffineDeterminant.lean. Its momentDet_affine theorem
discharges the former haffine premise in the annihilator-to-root bridge.
Column subtraction also identifies the weight-three slope with

\[
\det G_n,\qquad
(G_n)_{ij}=\frac1{(i+j+1)^3}-\frac1{(i+j+2)^3}.
\]

## 2. Prove the slope positive by finite algebra

The positive definiteness of G_n can be proved without moment integrals.
Let

\[
H_{ij}=\frac1{i+j+1},\qquad J_{ij}=\frac1{i+j+2}.
\]

Entrywise multiplication, denoted by a circle, gives the exact identity

\[
G_n=(H\circ J)\circ
\bigl(H\circ H+H\circ J+J\circ J\bigr).
\]

Both H and J are positive definite Cauchy matrices. A finite induction
proves this directly. For distinct positive nodes x_i, let

\[
Q_x(u)=\sum_{i,j}\frac{u_i u_j}{x_i+x_j}.
\]

Write s=x_0, let y be the remaining nodes, and put

\[
v_i=\frac{x_i-s}{x_i+s}u_i\qquad(i>0).
\]

Completion of a square gives

\[
Q_x(u)=
\frac{\left(u_0+2s\sum_{i>0}\frac{u_i}{s+x_i}\right)^2}{2s}
+Q_y(v).
\]

If a tail coefficient is nonzero, distinctness of the nodes makes v
nonzero, and induction gives a strictly positive tail. Otherwise u_0
is nonzero and the square is strictly positive.

Apply this to nodes i+1/2 for H and i+1 for J. The Schur product theorem
then proves G_n positive definite and det(G_n)>0. This also covers n=0,
whose determinant is 1.

Zeta3CauchyPositivity.lean supplies the real matrix proof.
Zeta3DeterminantAlgebra.lean transfers it to the rational matrix and
the actual determinant slope. The resulting root-uniqueness and
annihilator-to-root theorems have neither an affine input nor a
nonzero-slope input.

This closes the slope algebra for every order.

### Construct the normalized coefficients at every order

Zeta3AnnihilatorExistence.lean now proves

\[
\forall n\ \exists! (c_0,\ldots,c_n)\in\mathbb Q^{n+1}:
\quad
\sum_i c_i=1,\qquad
\sum_i\frac{c_i}{(i+j+1)^3}=0\quad(0\le j<n).
\]

The determinant vanishes at its existing rational root, so its matrix
has a nonzero rational kernel vector c. If sum(c_i)=0, changing X
does not change the matrix-vector product. The same vector would
therefore make the determinant vanish at both X=0 and X=1, contradicting
the positive slope. Division by the nonzero sum normalizes the vector.
Differences of adjacent kernel rows give the reciprocal-cube equations.

Two normalized solutions differ by a kernel vector whose coordinate
sum is zero. The same argument forces that difference to vanish,
proving uniqueness. The canonical family coefficients n is accompanied
by its full specification and exact candidate = determinantRoot identity.

These are finite algebra results at arbitrary order. The analytic
approximation error remains a separate task.

## 3. Supply the actual finite zeta enclosure

Write

\[
H_N^{(3)}=\sum_{j=1}^N j^{-3}.
\]

For x>0 put g(x)=1/(2x^2). The exact identities

\[
g(x)-g(x+1)-\frac1{(x+1)^3}
=\frac{3x+1}{2x^2(x+1)^3}\ge0,
\]
\[
\frac1{x^3}-\bigl(g(x)-g(x+1)\bigr)
=\frac{3x+2}{2x^3(x+1)^2}\ge0
\]

bound the positive reciprocal-cube tail by telescoping reciprocal
squares. Consequently, for every N>0,

\[
H_N^{(3)}+\frac1{2(N+1)^2}
\le\zeta(3)\le
H_N^{(3)}+\frac1{2N^2}.
\]

Zeta3FiniteEnclosure.lean identifies the series with Mathlib's actual
riemannZeta at 3 and supplies this proof from summability and finite
rational inequalities. It uses no assumed determinant enclosure.

At N=6,

\[
H_6^{(3)}=\frac{28567}{24000},
\]
\[
\frac{28567}{24000}+\frac1{98}
\le\zeta(3)\le
\frac{28567}{24000}+\frac1{72}.
\]

Exact rational comparisons give

\[
\frac65<\zeta(3)<\frac{29}{24}.
\]

They also give a sharper local result for the actual order-two root
r_2=4887/4105:

\[
\boxed{r_2+\frac1{101}<\zeta(3)<r_2+\frac1{72}.}
\]

In particular, the previous order-two seed's enclosure
r_2<zeta(3)<=r_2+1/36 now has an independent proof body.
The general all-order DeterminantEnclosure remains separate.

## 4. Strengthen the order-two interval certificate to factorial five

Use the refined lower endpoint

\[
\ell=r_2+\frac1{101}=\frac{497692}{414605}.
\]

Since

\[
\frac1{72}-\frac1{101}=\frac{29}{7272}<\frac1{240},
\]

the proven finite interval gives

\[
\ell<\zeta(3)\le\ell+\frac1{240}.
\]

With F=5!=120, U=497692, V=414605, and T=240,

\[
FU=144V+19920.
\]

The earlier literal integer checker succeeds because

\[
240\cdot19920+120\cdot414605
=54533400<99505200=240\cdot414605.
\]

It therefore proves

\[
\boxed{144<120\zeta(3)<145.}
\]

The integration module Zeta3FiniteProgress.lean exports

    ZETA3_FINITE_DENOMINATOR_EXCLUSION
      (q : Rat) (hq : q.den <= 5) : oddZeta 1 != (q : Real).

The theorem has no analytic enclosure or cofinal arithmetic argument.
Factorial clearing is its only final step.

The stronger finite endpoint ZETA3_FINITE_DIVISOR_EXCLUSION excludes
every rational whose denominator divides 120. Since 6 divides 120,
zeta3_ne_rat_den_le_six excludes all denominators at most six using the
same certificate; no new approximation or numerical search is involved.

The endpoint ell is a correction to the same order-two root, justified
on paper by the finite rational enclosure.
It is not a new definition of determinantRoot. In particular, this
certificate is not a claim that the older coarse determinantCheck 5 2
passes.

## 5. Complete the finite normalized minimum and matrix comparisons

Zeta3MomentQuadratic.lean casts the canonical rational coefficients c to
the reals without changing the existing root r_n. For every real X it proves

\[
M_n(X)c=(X-r_n)\mathbf1,
\qquad E_X(u)=u^{\mathsf T}M_n(X)u.
\]

Write alpha=sum(u_i) and w=u-alpha*c. The source proves sum(w_i)=0,
constructs q with w=Dq, where Dq=snoc(q,0)-cons(0,q), and proves

\[
E_X(u)=\alpha^2(X-r_n)+E_0(w),\qquad
E_X(Dq)=q^{\mathsf T}G_nq.
\]

The positive cube-difference matrix therefore gives the exact normalized
minimum, including its equality condition:

\[
\sum_i u_i=1\quad\Longrightarrow\quad
X-r_n\le E_X(u),
\qquad E_X(u)=X-r_n\iff u=c.
\]

These are finite identities for every order, including order zero. The
actual-zeta specialization is supplied directly as oddZeta 1; it does not
yet estimate the error.

Zeta3CauchyComparison.lean uses the positive matrices
C_a(i,j)=1/(i+j+a), a>0, in any finite dimension m. Exact identities express
the two cube-versus-square remainders as positive Hadamard products.
Finite telescoping then gives, for every natural N,

\[
\sum_{r=0}^{N-1}C_{a+r}^{\odot3}
\succeq \tfrac12(C_a^{\odot2}-C_{a+N}^{\odot2}),
\]
\[
\sum_{r=0}^{N-1}C_{a+r+1}^{\odot3}
\preceq \tfrac12(C_a^{\odot2}-C_{a+N}^{\odot2}).
\]

The same module proves the fixed positive-definite gaps between
one-half C_1 squared entrywise, B=one-half C_1 times C_2 entrywise,
and one-half C_2 squared entrywise. These finite strict gaps will supply
strictness after the separate non-strict limiting comparisons.

Both modules are imported by Zeta3FiniteProgress. CauchyComparison built in
the third attempt; MomentQuadratic and MomentSeries built in the following
worker-10 attempt at source d2a3b2d70e69746d49352e113633c5dc12ce8b18.
Zeta3MomentSeries supplies the scalar limiting passage, and the prepared
Zeta3AnalyticAdmission transfers finite beta certificates to
the strict actual error. The new Zeta3BetaOptimizer and Zeta3BetaMinimum
construct the all-order beta certificates, and Zeta3BetaAdmission supplies
the enclosure without an analytic input. The complete chain subsequently
passed on workers 3 and 4 at `546af6e9`. See
[the recursive optimizer](ZETA3_BETA_OPTIMIZER_B_TIER.md),
[the dual admission batch](ZETA3_DUAL_ADMISSION_B_TIER.md)
and [the matrix error bridge](ZETA3_MATRIX_ERROR_BRIDGE_B_TIER.md).

## 6. What this removes, and what remains

| Obligation | Result of this batch |
|---|---|
| Affine dependence of the actual determinant | General proof body for every weight and order |
| Nonzero weight-three slope | Positive determinant via finite Cauchy/Schur algebra |
| Normalized coefficients at every order | Existence, uniqueness, and exact readout as the original root |
| Exact moment minimum | Finite completion and unique normalized minimum; module built at d2a3b2d7 |
| Matrix tail comparisons | Positive remainder identities and finite telescoping; module built at 24e78b35 |
| Actual moment series and limiting comparisons | HasSum, telescoping, and strict beta comparisons; module built at d2a3b2d7 |
| Analytic admission | All-order construction from rational beta optimizers and their exact minima; built on E3/E4 at 546af6e9 |
| Arithmetic admission | Sharp two-branch check and full shifted interval check; the latter uses width O(n^-5) |
| Analytic enclosure for the order-two seed | Actual positive-series proof, with no enclosure input |
| First finite factorial exclusion | Extended to 5!, with an explicit cell and every denominator dividing 120 excluded |
| General n^-4 determinant enclosure | Strict all-order proof with no analytic hypothesis in Zeta3BetaAdmission; built on E3/E4 at 546af6e9 |
| Cofinal success of actual determinant certificates | Still unproved independently in this route |

Increasing a finite denominator bound does not prove irrationality.
The all-order optimizer and enclosure assembly now have matching dual
native work results. The independent cofinal arithmetic theorem remains
necessary. Separate exact Python calculations found shifted witnesses
through factorial index 10; these are finite evidence, not newly formalized
Lean certificates. See [the witness data](ZETA3_ARITHMETIC_WITNESSES.json).

## 7. Source and execution scope

Initial integration target, retained as historical context:

    package: attack-on-zeta
    target: +OddZetaConditional.Zeta3FiniteProgress:leanArts
    worker: leaner-e-03 (explicitly assigned by the user)

The first immutable request was
`zeta3-finite-progress-6e541a4b-e03-r1`, bound to source
`6e541a4bc17a84f0a832f1bad51b351f9bffe455`. Its
[native worker job](https://github.com/randogelist/test/actions/runs/47646344866/job/146072141029)
finished with build exit 1. The matching request, source, worker, phase,
and terminal record are retained in [the observation](ZETA3_FINITE_NATIVE_R1.json).

The first diagnostics identified an escaped outer summation binder in the
Cauchy completion-of-square proof and unexpanded finite determinants in the
two root calculations. Their first repair was checked by the second
immutable request, `zeta3-finite-progress-bee4dc38-e03-r2`, at source
`bee4dc38561ff4740c71eb90ada7a7a277a42360`.

That [second native job](https://github.com/randogelist/test/actions/runs/47646887435/job/146073808345)
built Zeta3CauchyPositivity, with nonfatal linter warnings. It finished with
build exit 1 because both finite determinant rewrites exposed bare functions
where Lean's implicit transparency required Matrix terms. The exact
source/request/worker binding and partial module result are retained in
[the second observation](ZETA3_FINITE_NATIVE_R2.json).

The r3 repair introduced Matrix.of-typed bridges for the concrete Fin 2
and Fin 3 determinants and keeps matrix constructors typed during the
downstream row/column algebra. All theorem statements and mathematical
inputs are preserved. The already-built Cauchy source is unchanged.

The third request, `zeta3-finite-progress-24e78b35-e03-r3`, checked source
`24e78b35223f73feb2b004615dc0d52d231a3e64`. It built ReciprocalCubes,
CauchyComparison, AffineDeterminant, DeterminantAlgebra, and
AnnihilatorExistence, then finished with build exit 1. The errors were in
FiniteEnclosure, DeterminantCertificate, and MomentQuadratic; see
[the r3 observation](ZETA3_FINITE_NATIVE_R3.json). Their new repairs use
explicit function equality and finite families, an explicitly cast harmonic
identity, parenthesized summation, and finite literal normalization.

The following user-assigned checks used worker 10 for Zeta3AnalyticAdmission
and worker 11 for Zeta3DualCertificate, both at source
d2a3b2d70e69746d49352e113633c5dc12ce8b18. Worker 10 built
MomentQuadratic, FiniteEnclosure, DualAdmission, and MomentSeries. Both
targets finished with build exit 1 in RationalInterval; worker 10 also
reported an unreduced numerator/denominator in the old finite seed.
See [the exact dual-batch observation](ZETA3_DUAL_NATIVE_R1.json).
The new repairs replace the unavailable multiplication APIs with explicit
order arguments and give the seed rational an explicit normalized form.
The following beta batch at `661db60e` built BetaMinimum and RationalInterval
but finished with build exit 1 in other modules; see
[the beta receipt](ZETA3_BETA_NATIVE_R1.json). After the scoped repairs,
the new user-assigned workers 3 and 4 both finished the full
Zeta3AnalyticWorkCheck target with exit 0 at
`546af6e9f3321f79d996a0de4e71e41eded00e26`. The matching request bindings,
terminal events and theorem-dependency diagnostics are recorded in
[the successful dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).

All source bodies retain the existing pinned foundation. Preparation and
correction used static inspection; no assistant-local Lean/Lake/kernel
execution or CI polling occurred. The observed integration pass establishes
native work acceptance of the analytic chain at its exact revision. It
does not establish the open cofinal arithmetic theorem or final certification.
