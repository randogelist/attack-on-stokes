# Zeta(3): the Euler arithmetic normal form

Branch: main. Target: B-Tier. Date: 2026-12-06.

Status: paper derivations and a bounded structural assessment. This note
introduces no Lean declaration, native work-pass claim, irrationality
assumption, or new numerical experiment. It does not change the original
determinant family. The accepted Euler/moment bridge is described in the
[cube-structure spine](ZETA3_CUBE_STRUCTURE_SPINE.md); the arithmetic
conclusions below are additional paper results.

The main results are exact. The Euler operator gives a unique rational
normal form for every integer polynomial. Its minimal universal
denominator clearer is precisely the cube of an lcm. Moreover, a
polynomial of one sign cannot give a shrinking linear form when this
universal clearer is used. Neither statement rules out extra cancellation
for a carefully selected signed family.

## 1. Definitions and the period readout

Put

\[
\mathcal E f(t)=t f'(t)+f(t),\qquad
L_s(t^j)=\frac1{(j+1)^s},\qquad
\ell_N=\operatorname{lcm}(1,\ldots,N),\quad \ell_0=1.
\]

Thus \(\mathcal E^3(t^j)=(j+1)^3t^j\), and the actual reciprocal-cube
functional satisfies

\[
L_3(\mathcal E^3 f)=f(1).
\tag{1.1}
\]

Let

\[
d\nu(t)=\tfrac12\log^2(t)\,dt,\qquad
d\mu(t)=\frac{d\nu(t)}{1-t},\qquad 0<t<1.
\]

The mass of \(\mu\) is \(\zeta(3)\). For a real polynomial \(P\), define

\[
\mathcal F(P)=\int_0^1 P(t)\,d\mu(t).
\]

This integral is absolutely convergent: the density is integrable at
zero and is asymptotic to \((1-t)/2\) at one. If
\(P(t)=\sum_{i=0}^N a_i t^i\), the finite geometric-series identity gives

\[
\mathcal F(P)
=P(1)\zeta(3)-\sum_{i=0}^N a_i H_i^{(3)},\qquad
H_i^{(3)}=\sum_{k=1}^i\frac1{k^3},\quad H_0^{(3)}=0.
\tag{1.2}
\]

No irrationality statement is used in this identity.

## 2. Exact normal form and its arithmetic content

**Theorem 2.1 (Euler normal form).** For every
\(P(t)=\sum_{i=0}^N a_i t^i\in\mathbb Q[t]\), there is a unique pair
\(A\in\mathbb Q\), \(R\in\mathbb Q[t]\) with \(\deg R\le N-1\)
(with \(R=0\) if \(N=0\)) such that

\[
\boxed{P=A+(1-t)\mathcal E^3R.}
\tag{2.1}
\]

It is given by

\[
A=P(1),\qquad
\tau_k=\sum_{i=k}^N a_i,\qquad
R(t)=-\sum_{k=1}^N\frac{\tau_k}{k^3}t^{k-1}.
\tag{2.2}
\]

Consequently,

\[
\boxed{\mathcal F(P)=A\zeta(3)+R(1),\qquad
R(1)=-\sum_{i=0}^N a_iH_i^{(3)}.}
\tag{2.3}
\]

**Proof.** The case \(N=0\) is immediate. For \(N\ge1\), the
coefficient of \(t^{k-1}\) in \(\mathcal E^3R\) is
\(-\tau_k\). Multiplication by \(1-t\) gives constant coefficient
\(-\tau_1=a_0-A\), coefficient
\(\tau_k-\tau_{k+1}=a_k\) for \(1\le k<N\), and leading
coefficient \(\tau_N=a_N\). This proves (2.1). Evaluation at one fixes
\(A\); multiplication by \(1-t\) and the diagonal operator
\(\mathcal E^3\) are injective on rational polynomials, giving
uniqueness. Integrating (2.1) against \(\mu\) and using (1.1) proves
the first formula in (2.3). Interchanging the two finite sums in (2.2)
proves the second. All degree assertions remain valid when the actual
degree of \(P\) is less than \(N\). \(\square\)

**Theorem 2.2 (minimal universal clearer).** Fix \(N\ge1\). A positive
integer \(D\) has the property

\[
D\sum_{i=0}^N a_iH_i^{(3)}\in\mathbb Z
\quad\text{for every }(a_0,\ldots,a_N)\in\mathbb Z^{N+1}
\tag{2.4}
\]

if and only if \(\ell_N^3\mid D\). In particular, the smallest such
positive integer is exactly \(\ell_N^3\).

**Proof.** Sufficiency follows because every \(k^3\), \(1\le k\le N\),
divides \(\ell_N^3\). For necessity, test
\(P=t^k-t^{k-1}\). Its coefficient of \(\zeta(3)\) is zero, while
\(\mathcal F(P)=-1/k^3\). Thus \(k^3\mid D\) for every such \(k\).
Taking the lcm gives \(\ell_N^3\mid D\). \(\square\)

This is a universal statement, not a claim that every selected polynomial
needs this factor. For integer coefficients, the exact smallest positive
integer that clears the *coefficients* of the normal-form polynomial
\(R\) is

\[
m(P)=\operatorname{lcm}_{1\le k\le N}
\frac{k^3}{\gcd(k^3,|\tau_k|)}.
\tag{2.5}
\]

The convention \(\gcd(k^3,0)=k^3\) makes zero tail sums harmless.
The reduced denominator of the scalar \(R(1)\) divides \(m(P)\) and
can be smaller because its rational summands can cancel. Thus the Euler
normal form identifies two distinct possible arithmetic improvements:
divisibility of the integer tail sums \(\tau_k\), and cancellation in
their weighted sum \(\sum_k\tau_k/k^3\). Neither improvement follows
from (1.1) alone.

## 3. A fully elementary lcm lower bound

We will use

\[
\boxed{\ell_d\ge2^{d-1}\qquad(d\ge1).}
\tag{3.1}
\]

Here is a finite proof. For \(0\le k\le d-1\), the integer
\(d\binom{d-1}{k}=d!/[k!(d-1-k)!]\) divides \(\ell_d\).
Indeed, for each prime \(p\), its valuation is

\[
\sum_{a\ge1}\left(
\left\lfloor\frac d{p^a}\right\rfloor
-\left\lfloor\frac k{p^a}\right\rfloor
-\left\lfloor\frac{d-1-k}{p^a}\right\rfloor\right).
\]

Every summand is zero or one, because the two subtracted arguments sum
to \(d-1\); summands vanish for \(p^a>d\). The valuation is therefore
at most \(\lfloor\log_p d\rfloor=v_p(\ell_d)\).
It follows that

\[
\ell_d\ge d\max_{0\le k<d}\binom{d-1}{k}
\ge\sum_{k=0}^{d-1}\binom{d-1}{k}=2^{d-1}.
\]

No prime number theorem is needed for this estimate or for Section 4.

## 4. A one-sign obstruction for the universal clearer

**Theorem 4.1.** Let \(P\in\mathbb Z[t]\) be a nonzero polynomial of
degree \(d\ge1\). Suppose either \(P\ge0\) throughout \([0,1]\),
or \(P\le0\) throughout \([0,1]\). Then

\[
\boxed{
\ell_d^3\,|\mathcal F(P)|
\ge\frac{2^d}{2048\,d^6}.
}
\tag{4.1}
\]

In particular, for any such family with degrees tending to infinity,
the universally cleared positive magnitudes tend to infinity.

**Proof.** Replace \(P\) by \(-P\) if necessary, so \(P\ge0\).
Let \(M=\max_{[0,1]}P>0\), and let \(a_d\) be its nonzero integer
leading coefficient.

First, the elementary Chebyshev extremal argument gives

\[
M\ge |a_d|\,2^{1-2d}\ge2^{1-2d}.
\tag{4.2}
\]

For completeness, \(2^{1-2d}T_d(2t-1)\) is monic and takes alternating
values \(\pm2^{1-2d}\) at its \(d+1\) extrema. If a monic degree-\(d\)
polynomial had strictly smaller uniform norm, subtracting it from this
Chebyshev polynomial would give at least \(d\) distinct zeros but degree
at most \(d-1\). Scaling by \(a_d\) proves (4.2).

Second, expand \(P((x+1)/2)=\sum_{j=0}^d b_jT_j(x)\). The cosine
coefficient formula gives \(|b_j|\le2M\) for \(j\ge1\), while
\(\|T_j'\|_{[-1,1]}\le j^2\). The latter follows from
\(T_j'(\cos\theta)=j\sin(j\theta)/\sin\theta\) and
\(|\sin(j\theta)|\le j|\sin\theta|\), with continuity at the
endpoints. Therefore

\[
\|P'\|_{[0,1]}
\le4M\sum_{j=1}^d j^2\le4d^3M.
\tag{4.3}
\]

Set \(\delta=1/(8d^3)\). From a point where \(P=M\), choose a
one-sided interval \(I\subset[0,1]\) of length \(\delta\). Such an
interval exists because \(\delta\le1/8\). Every point of \(I\) is
within \(\delta\) of the maximum point, so (4.3) implies
\(P\ge M/2\) on \(I\).

The inequality \(-\log t\ge1-t\) gives

\[
\frac{\log^2t}{2(1-t)}\ge\frac{1-t}{2}.
\]

Among subintervals of \([0,1]\) of length \(\delta\), the rightmost
one minimizes the integral of \(1-t\), with value \(\delta^2/2\).
Consequently,

\[
\mathcal F(P)\ge\frac M2\int_I\frac{1-t}{2}\,dt
\ge\frac{M\delta^2}{8}
=\frac M{512d^6}
\ge\frac{4^{-d}}{256d^6}.
\tag{4.4}
\]

Finally, (3.1) gives

\[
\ell_d^3\mathcal F(P)
\ge2^{3d-3}\frac{2^{-2d}}{256d^6}
=\frac{2^d}{2048d^6}.
\]

This proves (4.1). \(\square\)

The obstruction is deliberately narrow. It concerns a univariate
integer polynomial of one sign and the universal multiplier
\(\ell_d^3\). It does not apply to a signed polynomial whose integral
is small through cancellation, or to a smaller multiplier justified by
special arithmetic. It also does not apply merely because a different
representation of a signed form is a positive multiple integral. The
classical paired construction has exactly that latter feature and is
not contradicted by this theorem.

## 5. The explicit triple-ladder family and its identification

There is a concrete all-order family obtained by imposing all three
moment ladders. Define

\[
\mathcal T_n=\frac1{n!}\prod_{j=0}^{n-1}(\mathcal E+j),\qquad
P_n=\mathcal T_n^3(1-t)^{3n}.
\]

Since \(\mathcal T_n(t^k)=\binom{n+k}{n}t^k\),

\[
\boxed{
P_n(t)=\sum_{k=0}^{3n}(-1)^k
\binom{3n}{k}\binom{n+k}{n}^{\!3}t^k\in\mathbb Z[t].
}
\tag{5.1}
\]

Its Mellin transform, initially for \(s>0\), is exactly

\[
\boxed{
M_n(s)=\int_0^1t^{s-1}P_n(t)\,dt
=C_n\frac{\prod_{j=1}^n(s-j)^3}
 {\prod_{k=0}^{3n}(s+k)},\qquad
C_n=(-1)^n\frac{(3n)!}{(n!)^3}.
}
\tag{5.2}
\]

To verify this without an analytic approximation theorem, expand the
integral as \(\sum_k a_k/(s+k)\). The residue of the right-hand side
at \(-k\) is exactly the coefficient \(a_k\) in (5.1). Both rational
functions are proper, so matching all their simple-pole residues proves
equality. Comparing their coefficients of \(1/s\) at infinity gives
\(P_n(1)=C_n\).

The triple zeros in (5.2) give, for \(0\le j<n\) and \(r=0,1,2\),

\[
L_{r+1}(t^jP_n)
=\frac{(-1)^r}{r!}M_n^{(r)}(j+1)=0.
\tag{5.3}
\]

In particular, for \(n\ge1\), \(P_n\) changes sign: it is nonzero
and its ordinary integral is zero. The one-sign theorem therefore does
not decide its period size.

The exact scalar form is

\[
\mathcal B_n=\mathcal F(P_n)
=C_n\zeta(3)-\sum_{k=0}^{3n}a_kH_k^{(3)}
=\frac12\sum_{m=1}^{\infty}M_n''(m).
\tag{5.4}
\]

The last equality follows by expanding the finite partial-fraction
sum and using absolute convergence of the reciprocal-cube series.
It gives the safe integrality statement

\[
\ell_{3n}^3\mathcal B_n
\in\mathbb Z\zeta(3)+\mathbb Z.
\tag{5.5}
\]

This is the confluent type-II Jacobi--Piñeiro family with weights
\(1,-\log t,\tfrac12\log^2t\) and equal multi-index \((n,n,n)\),
up to normalization. Its Mellin description is the corresponding
specialization of Theorem 2.4 in Smet--Van Assche,
[Mellin transforms for multiple Jacobi--Piñeiro polynomials](https://wis.kuleuven.be/analyse/members/walter/mellin.pdf).
Thus (5.1) is an explicit consequence of our operator ladder, but is not
a structurally new polynomial construction.

Using the established PNT consequence \(\log\ell_N\sim N\), the safe
clearing cost in (5.5) has rate

\[
(\ell_{3n}^3)^{1/n}\longrightarrow e^9.
\]

A sufficient analytic input for shrinking these full-sequence forms
would therefore be

\[
\limsup_{n\to\infty}|\mathcal B_n|^{1/n}<e^{-9},
\tag{5.6}
\]

together with nonvanishing for infinitely many \(n\). A suitable
subsequence version or a proved smaller clearer could also suffice.
This note proves neither such estimate nor the required nonvanishing;
no provisional saddle calculation is used as a theorem. The PNT input
is an established theorem, not an additional research conjecture; see
[DLMF 27.12](https://dlmf.nist.gov/27.12) and the elementary
\(\pi\)-to-\(\psi\) passage recorded in the
[paired-route note](ZETA3_PAIRED_MOMENT_ARITHMETIC_ROUTE.md).

The successful mixed-type construction in Section 3 of Smet--Van Assche
uses polynomial/logarithmic forms with double Mellin poles and double
orthogonality zeros. It recovers the classical Apéry architecture. Its
success must not be transferred to (5.1) without a separate argument,
or presented as a structurally independent completion of the original
reciprocal-cube determinant route.

## 6. Consequence for the present frontier

Starting from the accepted Euler identity, Theorem 2.1 derives the exact
normal form at the paper level and explains why cube denominators appear. The minimality
theorem prevents a universal arithmetic improvement from being inferred
from that identity alone. The one-sign theorem excludes a broad direct
positivity construction with universal clearing. The triple-ladder
construction gives explicit integer coefficients and exact simultaneous
orthogonality, but enters an established Hermite--Padé family and still
needs its own arithmetic/analytic balance.

The original canonical roots, their reduced denominator problem, and
the cofinal shifted certificate remain open. No result here supplies
the missing global gcd or cofinal-residue theorem.
