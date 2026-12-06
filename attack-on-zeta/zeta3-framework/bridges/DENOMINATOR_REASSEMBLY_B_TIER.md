# First native denominator reassembly — complete B-Tier bridge

Date: 2026-12-06. Scope: the first PNT-edge replacement in the ζ(3) chain.

Status: complete on-paper derivation from the selected native quantitative
endpoint and retained Beukers data. Lean encoding and native compilation of
this bridge are outstanding. The original unconditional theorem is preserved.

## 1. Selected input and literal normalization

Take the principal specialization of the full-AHVR raw-character estimate
as an authorized native project input:

\[
\exists L,C\ge0\quad\forall t>1:\quad
\|\operatorname{psiError}(\mathbf1,t)\|
\le C(L+\log t)^2\sqrt t.
\tag{E01}
\]

Here \(\mathbf1\) is the character of modulus one. This is the output of the
historical theorem under the standing full AHVR input. It is not inferred
from weak sharp AHVRPNT in this bridge.

The source definitions at the exact AHVRPNT revision
\(\texttt{03d04eadf1a3f54943ee2020a54492f552deaab7}\) are:

\[
\begin{aligned}
\operatorname{twistCoeff}(\chi,m)&=\chi(m)\Lambda(m),\\
\operatorname{psiSum}(\chi,t)&=
 \sum_{m=0}^{\lfloor t\rfloor}\operatorname{twistCoeff}(\chi,m),\\
\operatorname{psiError}(\chi,t)&=
 \operatorname{psiSum}(\chi,t)-\mathbf1_{\{q=1\}}t .
\end{aligned}
\]

The cutoff is inclusive. There is no half-weight endpoint correction in
these definitions. At an integer \(n\ge1\), the modulus-one character is
one and \(\Lambda(0)=\Lambda(1)=0\), so

\[
\operatorname{psiError}(\mathbf1,n)
  =(\psi(n)-n:\mathbb C),\qquad
\psi(n):=\sum_{m=1}^{n}\Lambda(m).
\tag{B01}
\]

The complex norm of this real value is its absolute value. Therefore E01
gives

\[
|\psi(n)-n|\le C(L+\log n)^2\sqrt n,\qquad n\ge2.
\tag{1}
\]

Sources:
[arithmetic definitions](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeArithmetic.lean),
[Mellin arithmetic definitions](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeMellin.lean),
[raw estimate type](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeBoundary.lean),
[full-AHVR provider](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean).

## 2. Finite arithmetic bridge: log LCM is the von Mangoldt sum

Let
\[
d_n=\operatorname{lcm}(1,\ldots,n).
\]

For each prime \(p\), the exponent of \(p\) in \(d_n\) is
\[
v_p(d_n)=\max\{k\in\mathbb N:p^k\le n\}.
\]

Indeed, \(p^k\mid d_n\) precisely when some integer at most \(n\) is divisible
by \(p^k\); this is equivalent to \(p^k\le n\). Finite prime factorization and
the definition of the von Mangoldt function now give

\[
\begin{aligned}
\log d_n
 &=\sum_{p\le n}v_p(d_n)\log p\\
 &=\sum_{p^k\le n,\ k\ge1}\log p\\
 &=\sum_{m=1}^{n}\Lambda(m)
 =\psi(n).
\end{aligned}
\tag{B02}
\]

This identity uses finite arithmetic, not PNT.

## 3. Quantitative native output to the denominator budget

Because \(e^3<21\), define
\[
\eta=\frac{\log21-3}{6}>0.
\]
Then
\[
3(1+\eta)=\frac{3+\log21}{2}<\log21.
\tag{2}
\]

For completeness, \(e<11/4\) follows directly from its exponential series:
the terms through \(1/3!\) sum to \(8/3\), and the remaining tail is at most
\((1/4!)/(1-1/5)=5/96\). Thus \(e\le87/32<11/4\), and
\((11/4)^3=1331/64<21\).

For the fixed constants \(L,C\) from E01,
\[
\frac{C(L+\log n)^2}{\sqrt n}\longrightarrow0.
\]
Consequently, there is \(N\ge2\) such that the expression is at most \(\eta\)
whenever \(n\ge N\). Equation (1) then gives
\[
\psi(n)\le(1+\eta)n.
\]

Combining B02 with (2),
\[
3\log d_n
\le3(1+\eta)n
<n\log21.
\]
Exponentiating,
\[
d_n^3<21^n\qquad(n\ge N).
\tag{3}
\]

In particular,
\[
\boxed{\forall N_0\ \exists n\ge N_0:\quad d_n^3\le21^n.}
\tag{B03}
\]

This is the exact receiving budget. The derivation does not introduce an
ordinary PNT or prime-counting asymptotic as an intermediate theorem.

## 4. Generic cofinal positive-form bridge

### Statement

Let \(x\in\mathbb R\). Suppose \(D_n\in\mathbb N\), \(I_n\in\mathbb R\), and
constants \(C>0\), \(0<b<a\), satisfy:

\[
\begin{gathered}
D_n>0,\qquad 0<I_n\le C/a^n,\\
\forall n\ \exists A,B\in\mathbb Z:\quad D_nI_n=Ax+B,\\
\forall N\ \exists n\ge N:\quad D_n\le b^n.
\end{gathered}
\]

Then \(x\) is irrational.

Suggested receiving theorem:
**COFINAL_DENOMINATOR_POSITIVE_FORM_IRRATIONALITY**.

### Proof

Suppose \(x=p/q\), where \(p\in\mathbb Z\) and \(q\) is a positive integer.
At every index, choose the supplied \(A,B\). Then
\[
qD_nI_n=Ap+qB\in\mathbb Z.
\]
Since this integer is positive, it is at least one.

As \(0<b/a<1\), choose \(N\) such that
\[
qC(b/a)^n<1\qquad(n\ge N).
\]
Choose a good index \(n\ge N\) from the cofinal denominator condition.
At that same index,
\[
0<qD_nI_n
\le qC(b/a)^n
<1,
\]
contradicting integrality. Hence \(x\notin\mathbb Q\). \(\square\)

Only per-index integer coefficients are needed. No uniform coefficient
choice or intersection of independent cofinal sets is required.

## 5. Reassembly for the preserved ζ(3) family

Set
\[
Z=\sum_{m=1}^{\infty}m^{-3},\quad
D_n=d_n^3,\quad I_n=JJ_n,\quad
a=24,\quad b=21,\quad C=2Z.
\]

The retained source declarations supply:

- **linear_int**: \(d_n^3JJ_n\in\mathbb Z+\mathbb Z Z\).
- **fin_d_neq_zero**: \(d_n>0\).
- **JJ_pos**: \(JJ_n>0\).
- **JJ_upper**: \(JJ_n\le 2Z\,24^{-n}\).

Also \(C>0\): for example the last two statements at \(n=0\) give
\(0<JJ_0\le2Z\). These facts do not use the already-proved irrationality
theorem as an input to this new bridge.

B03 supplies the remaining denominator condition. Thus
\[
\boxed{
\text{principal native raw estimate}
+\text{retained exact Beukers data}
\Longrightarrow
Z\notin\mathbb Q .
}
\]

At a good index the decisive bound is
\[
0<d_n^3JJ_n\le2Z(7/8)^n.
\]

This replaces the original PNT-dependent tail by the native quantitative
edge plus finite arithmetic and geometric reassembly. It leaves replacement
of the Beukers construction itself to subsequent two-stage passes.

## 6. Formalization boundary

The local **NativeArithmetic.principalRawCharacterEstimate** is an explicit
authorized native-provider axiom. B01–B03 and the integer-gap argument above
are bridges to formalize, not additional axioms.

The alternative should first be stated with the raw-estimate input explicit,
then specialized to that selected axiom. The baseline unconditional theorem
is unchanged. This document does not record a Lean proof or native pass.
