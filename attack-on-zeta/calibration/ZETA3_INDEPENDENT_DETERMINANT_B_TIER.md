# Zeta(3): the existing determinant, exact arithmetic, and the remaining proof

Status: **B-Tier derivation with a dual native analytic work pass. The independent
irrationality proof is not closed.** Workers 3 and 4 both built the complete
analytic integration at source `546af6e9f3321f79d996a0de4e71e41eded00e26`.
The strict actual-root enclosure has no research input; the irrationality
receiver still takes CofinalShiftedCertificate. See
[the exact dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json) and
[the closure record](ZETA3_CLOSURE_WORK_B_TIER.md). No final certification
is claimed.

Follow-up: [the finite-step batch](ZETA3_FINITE_STEPS_B_TIER.md) now
supplies general affine and positive-slope proof bodies,
all-order normalized coefficients, an exact unique normalized quadratic
minimum, actual moment-series comparisons, and an actual finite zeta enclosure.
It removes the analytic premise from the
order-two seed and extends the finite exclusion to every denominator
dividing 120. The new [recursive beta optimizer](ZETA3_BETA_OPTIMIZER_B_TIER.md)
and integration now supply the all-order error bounds with matching dual
native work evidence. The independent cofinal arithmetic claim remains open.

The subsequent [arithmetic investigation](ZETA3_ARITHMETIC_BASELINE_AND_BARRIERS.md)
identifies these roots exactly with Ferguson's published Hankel approximants,
proves that standard LCM-cleared linear forms grow, and isolates the reduced
arithmetic required by a direct small-form route. Exact Python witnesses
extend the shifted finite search through factorial index 10; these large
witnesses have not been added as Lean certificates.

Initial source inventory: attack-on-stokes/main at
b77aa2b2fede16030a0bf6dd42697cd6c8905d67. The package retains Lean 4.33.0 and
Mathlib db584cd6d46c92f209a44c0f1c829460d327499d. The broader MMSM goal is
unchanged. This note develops the literal determinant already in the zeta
package; it does not import an irrationality theorem for zeta(3), an
irrationality measure, or a Mo271 result. This branch explores a direct
integer exclusion after the same determinant approximation. It does not
assert a bound for the earlier selected prime energy.

## 1. What already exists

Paths in the table are relative to the repository root.

| Existing source | Reusable part | Remaining limitation |
|---|---|---|
| attack-on-zeta/OddZetaConditional.lean | Actual Mathlib oddZeta; harmonic sums; momentDet; determinantRoot; generic phase and irrationality interfaces | PhaseData 1 has not been constructed in the inspected source |
| attack-on-zeta-odd/B-Tier.txt | Positive moment and endpoint-Christoffel determinant method, developed there at weight seven | Specialization and concrete arithmetic need to be supplied for weight three |
| attack-on-zeta/OddZetaConditional/FactorialSeparation.lean | Rational factorial clearing; tail-lock argument; universal factorial-separation equivalence | Does not establish cofinal separation for the actual zeta value |
| attack-on-zeta/OddZetaConditional/Zeta7EulerCertificate.lean | Exact integer interval-check pattern and finite soundness | Specialized to zeta(7); cofinal success remains an input |
| attack-on-zeta/OddZetaConditional/Zeta7EulerEnclosure.lean | Prepared classical gamma/eta enclosure proof bodies | An enclosure does not establish arithmetic cofinality |
| attack-on-zeta/OddZetaConditional/Zeta7DiagonalEuler.lean and Zeta7DiagonalEquivalence.lean | One-index residue condition; equivalence with irrationality | Reverse direction assumes irrationality; it cannot supply an independent proof |
| attack-on-zeta/calibration/ZETA3_ZETA5_SMALL_CIRCLE.md | Small-circle calibration under a finite irrationality measure | That measure assumption already implies irrationality |

SoftAxioms, HistoricalNativeAxioms, and the admitted AHVRPNT donor are not
imports of the new modules. The existing HVR interfaces do not provide a
bound for this growing family of selected phases merely by being instantiated.

The first two added modules were:

- OddZetaConditional/Zeta3ReciprocalCubes.lean: finite annihilator identities,
  a nonzero kernel vector, determinant vanishing, and the exact first roots.
- OddZetaConditional/Zeta3DeterminantCertificate.lean: a literal integer
  remainder check, finite soundness, the order-two seed, and a conditional
  cofinal receiver.

## 2. Fix the actual determinant

Write x = zeta(3), and define

\[
H_j=\sum_{\ell=1}^{j}\ell^{-3},\qquad H_0=0,
\]
\[
\Delta_n(X)=\det[X-H_{i+j}]_{0\le i,j\le n},\qquad
r_n=-\frac{\Delta_n(0)}{\Delta_n(1)-\Delta_n(0)}.
\]

These are precisely harmonic 3, momentDet 3 n, and determinantRoot 3 n
from the existing source. In the formal target, x is oddZeta 1, the real
part of Mathlib's riemannZeta at 3.

Let

\[
d\mu(t)=\frac{(-\log t)^2}{2(1-t)}\,dt,\qquad 0<t<1.
\]

Expanding 1/(1-t), using nonnegativity, and integrating each term gives

\[
\int_0^1t^j\,d\mu(t)
=\sum_{\ell=j+1}^{\infty}\ell^{-3}
=x-H_j.
\]

Every nonzero polynomial has positive squared integral against this density.
Consequently the corresponding moment matrices are positive definite.
These facts use no irrationality input.

## 3. A rational Gram formula for the root and its slope

For n >= 1, define the n by n rational matrix and rational vector

\[
G_{ij}=\frac1{(i+j+1)^3}-\frac1{(i+j+2)^3},\qquad
b_i=\frac1{(i+1)^3},\qquad 0\le i,j<n.
\]

Use the polynomial basis

\[
1,\quad 1-t,\quad t(1-t),\quad\ldots,\quad t^{n-1}(1-t).
\]

The change-of-basis matrix has determinant (-1)^n, whose square is one.
In this basis the same bilinear form has matrix

\[
\begin{pmatrix}X&b^{\mathsf T}\\ b&G\end{pmatrix}.
\]

Indeed, first differences of x-H_j are reciprocal cubes; second
differences give G. Therefore, as an identity of polynomials in X,

\[
\boxed{\Delta_n(X)=\det(G)\bigl(X-b^{\mathsf T}G^{-1}b\bigr).}
\]

The matrix G is the Gram matrix of 1,t,...,t^(n-1) for

\[
d\nu(t)=\frac{(1-t)(-\log t)^2}{2}\,dt.
\]

Thus det(G)>0. This proves that the determinant is affine, its slope is
nonzero, and

\[
\boxed{r_n=b^{\mathsf T}G^{-1}b\in\mathbb Q.}
\]

For n=0 one has Delta_0(X)=X and r_0=0. The later bounds and certificates
use n>=1.

This argument removes any need to assume the affine identity or its
nonzero slope at the paper level. The follow-up modules
Zeta3AffineDeterminant and Zeta3DeterminantAlgebra now contain general
proof bodies discharging both inputs. Both modules built in the third
native attempt, which also built the finite roots and annihilator existence.
The full integration still failed in three separate modules.

## 4. Exact integer cofactor construction

This construction supplies rational coefficients for every n>=1.
Put

\[
L=\operatorname{lcm}(1,2,\ldots,2n),\qquad
C_{ji}=\left(\frac L{i+j+1}\right)^3
\quad(0\le j<n,\ 0\le i\le n).
\]

Each C entry is an integer. Let C^(i) denote C with column i removed,
and define

\[
d_i=(-1)^{n+i}\det C^{(i)},\qquad s=\sum_{i=0}^n d_i.
\]

Cofactor expansion gives C d = 0. Moreover,

\[
s=\det\begin{pmatrix}C\\1\ \cdots\ 1\end{pmatrix}
=L^{3n}\det G>0.
\]

For the second equality, replace column i by column i minus column i+1
for i=0,...,n-1, in increasing order. The last row becomes (0,...,0,1);
the remaining block is L^3 G.

Hence q_i=d_i/s are well-defined rational numbers satisfying

\[
\sum_{i=0}^nq_i=1,\qquad
\sum_{i=0}^n\frac{q_i}{(i+j+1)^3}=0
\quad(0\le j<n).
\]

Telescoping the harmonic sums proves

\[
\sum_iq_iH_{i+j}=\sum_iq_iH_i
\quad(0\le j\le n).
\]

Thus the nonzero vector q is in the kernel of the existing moment matrix
at the rational candidate sum(q_i H_i). This is the finite chain prepared
in Zeta3ReciprocalCubes.lean.

There is also a complete integer identity. Define

\[
U=\sum_{i=0}^n d_i(L^3H_i)\in\mathbb Z,\qquad
V=L^3s\in\mathbb Z_{>0}.
\]

Every L^3 H_i is an integer. Consecutive row differences in the original
determinant, followed by expansion along its remaining affine row, give

\[
\boxed{L^{3n+3}\Delta_n(X)=VX-U.}
\]

In particular r_n=U/V. This is an exact identification with the existing
root, not an asymptotic comparison with another approximating sequence.
Reducing U/V is optional for the certificate below.

### First two orders

At n=1, L=2, C=(8,1), d=(-1,8), and s=7. This gives

\[
(U,V)=(64,56),\qquad r_1=\frac87.
\]

At n=2,

\[
C=\begin{pmatrix}1728&216&64\\216&64&27\end{pmatrix},\qquad
d=(1736,-32832,63936)=8(217,-4104,7992).
\]

Thus s=32840 and

\[
(U,V)=(67557888,56747520),\qquad
\boxed{r_2=\frac{4887}{4105}.}
\]

The reduced denominator is 4105=5*821. In particular, the harmonic-input
denominators do not bound the prime support of the normalized root:
division by the cofactor sum introduces additional primes. Any argument
that clears r_n using only lcm(1,...,2n)^3 is already false at n=1.

### A constraint on cancellation of new denominator primes

There is a useful exact arithmetic identity behind the cofactor sum.
Let

\[
D_j=\det[(a+b+1)^{-3}]_{0\le a,b<j},\qquad D_0=1,
\]

and let p_j be the monic orthogonal polynomial for
dw(t)=(-log t)^2 dt/2. Define its second-kind polynomial by

\[
P_j(z)=\int_0^1\frac{p_j(z)-p_j(t)}{z-t}\,dw(t).
\]

The quotient is a polynomial, so this definition needs no singular
integral. Put A_j=D_jP_j(1) and B_j=D_jp_j(1). The cofactor construction
gives

\[
r_n=A_n/B_n,\qquad
(U,V)=L^{3n+3}(A_n,B_n).
\]

The monic three-term recurrence gives

\[
P_np_{n-1}-P_{n-1}p_n=D_n/D_{n-1}.
\]

For completeness, both p_j and P_j obey the same recurrence from j>=1.
The determinant of two successive solutions is multiplied at step j by
the norm ratio h_j/h_(j-1); it starts at P_1*p_0-P_0*p_1=1.
Since h_(n-1)=D_n/D_(n-1), the displayed identity follows. Evaluating at
1 and clearing the two determinants yields

\[
\boxed{A_nB_{n-1}-A_{n-1}B_n=D_n^2.}
\]

For a prime ell>2n all A_j,B_j with j<=n are ell-integral: their
determinant expressions involve only reciprocal integers at most 2n.
Also L is an ell-unit. Therefore

\[
v_\ell(\gcd(U,V))\le 2v_\ell(D_n).
\]

In particular, when D_n is an ell-unit, any ell factor of V cannot
cancel against U. At n=2, D_2=37/1728 is an 821-unit, so the factor
821 in the cofactor sum necessarily survives in the reduced denominator.

This is a cancellation constraint, proved on paper here. It controls
prime factors of the denominator, not the location of the factorial
residue. It does not supply the missing cofinal inequality.

## 5. The approximation estimate, proved from the actual coefficients

Let q(t)=sum(q_i t^i). Its annihilation equations imply

\[
\int_0^1q(t)(1-t)t^j\,d\mu(t)=0\qquad(0\le j<n).
\]

Every polynomial v of degree at most n with v(1)=0 is (1-t) times a
polynomial of degree at most n-1. Thus q is orthogonal to every allowed
variation in the affine space P(1)=1.

Taking v=q-1 gives

\[
\int q^2\,d\mu=\int q\,d\mu=x-\sum_iq_iH_i=x-r_n.
\]

For every other P with deg(P)<=n and P(1)=1, orthogonality also gives

\[
\int P^2\,d\mu=\int q^2\,d\mu+\int(P-q)^2\,d\mu.
\]

Consequently

\[
\boxed{x-r_n=
\min_{\deg P\le n,\ P(1)=1}\int_0^1P(t)^2\,d\mu(t)>0.}
\]

The elementary inequalities

\[
1-t\le-\log t\le\frac{1-t}{\sqrt t}
\]

give

\[
\frac{1-t}{2}\le\frac{d\mu}{dt}
\le\frac{1-t}{2t}.
\]

For the Jacobi weight (1-t)/2, the endpoint minimum is exactly

\[
\min_{\deg P\le n,\ P(1)=1}
\int_0^1P(t)^2\frac{1-t}{2}\,dt
=\frac1{[(n+1)(n+2)]^2}.
\]

To see the normalization, shifted Jacobi polynomials
P_j^(1,0)(2t-1) have endpoint value j+1 and squared norm 1/(2j+2)
for weight 1-t. The reciprocal endpoint minimum for that weight is
sum_{j=0}^n 2(j+1)^3 = (n+1)^2(n+2)^2/2; scaling the weight by 1/2
gives the displayed formula. Standard norms and endpoint values are in
[DLMF 18.3](https://dlmf.nist.gov/18.3) and
[DLMF 18.5.7](https://dlmf.nist.gov/18.5#E7).

The lower comparison therefore yields the lower bound. For the upper
bound, take P=tQ where Q is the degree n-1 Jacobi minimizer. Then

\[
\int P^2\,d\mu\le\int Q^2\frac{1-t}{2}\,dt.
\]

We have obtained

\[
\boxed{\frac1{[(n+1)(n+2)]^2}
\le x-r_n\le\frac1{[n(n+1)]^2}}\qquad(n\ge1).
\]

In particular n^4(x-r_n) tends to 1. The proof uses the actual reciprocal
cubes, positivity, and an elementary Jacobi comparison. It does not use
Apéry's irrationality theorem.

The formal source currently represents the strict lower approximation
and the upper bound as DeterminantEnclosure. The foregoing is its paper
proof, not a claim that the Lean proof body has been completed.

## 6. The exact finite arithmetic certificate

Let F=k!, let n>=1, and write r_n=U/V with V>0. Put

\[
T=n^2(n+1)^2,\qquad
FU=bV+R,\qquad 0\le R<V.
\]

The check is

\[
\boxed{TR+FV<TV.}\tag{C}
\]

It says R/V+F/T<1. The proved approximation bounds now give

\[
0<Fx-b=\frac RV+F(x-r_n)
\le\frac RV+\frac FT<1.
\]

Hence F*x is not an integer. In particular x cannot be a rational whose
denominator divides k!, including every rational of denominator at most k.

This is the generic rawCheck_sound proof in the new source. Its
assumptions are finite interval bounds; no distribution or limiting
argument is hidden in the checker. The strict inequality in (C) is
intentional: the available formal enclosure uses a non-strict upper bound.

### A complete finite seed

Use k=3 and n=2. Then

\[
F=6,\quad T=36,\quad U=4887,\quad V=4105,\quad
6U=7V+587.
\]

The check is the explicit integer inequality

\[
36\cdot587+6\cdot4105=45762<147780=36\cdot4105.
\]

Therefore the paper enclosure proves

\[
7<6\zeta(3)<8.
\]

The original certificate source includes the exact determinant calculation
determinantRoot_two and the seed determinantCheck_three_two.
Zeta3FiniteEnclosure now supplies the order-two enclosure without an
analytic input, and Zeta3FiniteProgress derives the finite exclusion and
a refined factorial-five certificate. These exclude finite sets of
denominators; they are not infinite irrationality certificates.

## 7. The precise remaining arithmetic theorem

The Lean receiver allows the determinant order n to be chosen separately
for each factorial index k. This relaxes the earlier coupling
n=2^m and h=floor(sqrt(m))!, while retaining exactly the same roots.
It asks for

\[
\forall N\ \exists k\ge N\ \exists n\ge1:
\quad T_nR_{k,n}+k!V_n<T_nV_n.
\]

Once proved independently for these actual roots, this statement closes
the proof: a hypothetical rational x=a/b is contradicted by a passing
check at some k>=b.

One possible one-index target is n=k!. This is a legitimate subsequence
of the same determinant family, without changing its definition. Put
n=k!, R_k=(nU_n) mod V_n. A sufficient target is

\[
\forall K\ \exists k\ge K:\qquad
n^2(n+1)^2R_k+nV_n<n^2(n+1)^2V_n.
\]

This is **not proved** here. Taking continued fractions after assuming
irrationality would not prove it independently.

The two-sided enclosure gives a narrower description of where a diagonal
check could fail. Since n=k!, one has F/T<1. A successful exclusion follows
if either

\[
\frac{R_k}{V_n}+\frac{n}{n^2(n+1)^2}<1
\]

or

\[
\frac{R_k}{V_n}+\frac{n}{(n+1)^2(n+2)^2}>1.
\]

The unresolved band for R_k/V_n has width

\[
n\left(\frac1{n^2(n+1)^2}
-\frac1{(n+1)^2(n+2)^2}\right)
=\frac4{n(n+1)(n+2)^2}.
\]

Making this band narrow does not show that the deterministic residues
avoid it. A residue theorem for the actual cofactor sums is still needed.

## 8. Why the current estimates do not silently finish the proof

First, a positive Hankel form and the exact n^-4 approximation scale
are compatible with a rational target. Replace mu by

\[
d\widetilde\mu(t)=\frac{1-t}{2}\,dt.
\]

Its total mass is 1/4, all its moments are rational, and the analogous
affine determinant roots satisfy

\[
\widetilde r_n=\frac14-\frac1{[(n+1)(n+2)]^2}.
\]

This model has positivity, rational roots, the same endpoint error order,
and the same leading constant 1. Nevertheless the target is rational.
It also fails the cofinal exclusion once the factorial clears 1/4.
Any valid completion must use more arithmetic than these shared facts.

Second, replacing the minimizer by integer polynomials inside the same
one-variable positive form cannot yield exponential smallness. For
P in Z[t] with P(1) nonzero and degree at most n,

\[
\int P^2\,d\mu
\ge\frac{P(1)^2}{[(n+1)(n+2)]^2}
\ge\frac1{[(n+1)(n+2)]^2}.
\]

Third, residue-average bounds for prime sums do not bound the residue
selected by these determinant coefficients. AHVRPNT controls prime
statistics in its stated scope; no inspected theorem supplies the
specific cofinal arithmetic inequality above.

There is a classical complete alternative using Legendre polynomials,
controlled denominators, and Beukers' positive triple integral. It does
not require importing a finished irrationality theorem, but its linear
forms belong to the Apéry/Beukers family. It must not be presented as a
completion of this distinct determinant-phase mechanism. The primary
paper [Borwein, Erdélyi and Zhang, Orthogonality and Irrationality](https://people.tamu.edu/~terdelyi/papers-online/zeta.pdf)
explicitly explains how its logarithmic orthogonal forms reproduce the
Apéry estimates and Beukers integrals.

## 9. Evidence and next mathematical target

The completed work at the paper level is the exact Gram/cofactor identity,
construction of annihilators at every order, the endpoint error bounds,
and finite certificate soundness. The Lean modules cover the
finite annihilator identities, actual first roots, finite arithmetic
soundness, the exact normalized moment minimum, finite matrix comparisons,
and the explicitly conditional receiver.

The recursive finite beta optimizer, exact comparison minimum, and all-order
strict enclosure in [the error bridge](ZETA3_MATRIX_ERROR_BRIDGE_B_TIER.md)
now have matching native work passes on workers 3 and 4 at `546af6e9`.
They add no research input to the analytic theorem.

The remaining mathematical step is to prove cofinal success of the actual
shifted determinant remainder inequality. This is an unresolved theorem,
not merely a formalization task. The current finite witnesses and analytic
estimates do not supply it.

The immediate research object is the integer pair (U_n,V_n), especially
the residue (k!U_n) mod V_n and the cofactor sum s_n. The next useful
result would be an arithmetic recurrence, congruence, or lower bound that
forces those actual residues outside the narrow band cofinally.

Initial native integration target, retained as historical evidence:

    package: attack-on-zeta
    target: +OddZetaConditional.Zeta3FiniteProgress:leanArts
    worker: leaner-e-03

The first request at source 6e541a4bc17a84f0a832f1bad51b351f9bffe455
finished with build exit 1; [its bound observation](ZETA3_FINITE_NATIVE_R1.json)
records the source diagnostics. The second request at
bee4dc38561ff4740c71eb90ada7a7a277a42360 also finished with build exit 1,
while building Zeta3CauchyPositivity successfully; see
[the second bound observation](ZETA3_FINITE_NATIVE_R2.json).
The third request at 24e78b35223f73feb2b004615dc0d52d231a3e64 built five
further modules and still finished with build exit 1; see
[the third bound observation](ZETA3_FINITE_NATIVE_R3.json).
At source d2a3b2d70e69746d49352e113633c5dc12ce8b18, worker 10 built
MomentQuadratic, FiniteEnclosure, DualAdmission, and MomentSeries, while
both worker-10/11 targets finished with build exit 1. See
[the dual-batch bound observation](ZETA3_DUAL_NATIVE_R1.json).
The first beta batch at `661db60e` built BetaMinimum and RationalInterval
but finished with build exit 1 elsewhere; see
[the beta observation](ZETA3_BETA_NATIVE_R1.json). After the remaining scoped
repairs, both assigned workers 3 and 4 finished Zeta3AnalyticWorkCheck with
build exit 0 at `546af6e9f3321f79d996a0de4e71e41eded00e26`. Its exact theorem
types and dependency outputs are retained in
[the successful dual observation](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).
The native analytic work pass, final certification, and a proof of the
open cofinal theorem remain separate.
