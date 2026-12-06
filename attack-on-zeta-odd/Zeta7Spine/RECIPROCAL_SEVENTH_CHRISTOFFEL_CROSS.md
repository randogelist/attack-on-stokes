# Reciprocal-seventh Hankel roots: exact error, prime dilation, and the remaining content frontier

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: new paper derivation, compared with pinned project sources.

The actual generic harmonic determinant already present in the project has
a particularly sharp specialization at exponent seven. For its rational
root \(r_n=\texttt{AttackOnZeta.determinantRoot}\;7\;n\), this note proves

\[
\boxed{n^{12}\bigl(\zeta(7)-r_n\bigr)\longrightarrow120.}
\tag{R1}
\]

For every odd prime \(p\ne127\), its actual reduced denominator satisfies

\[
\boxed{q_p=\operatorname{den}(r_p)=p^7u_p,\qquad p\nmid u_p.}
\tag{R2}
\]

Consequently an unbounded subsequence of such primes on which
\(u_p/p^5\to0\) would supply a degree-one irrationality witness. No such
bound on \(u_p\) is proved here. The exact error theorem also matches the
exponent \(4k=12\) in the existing \(\texttt{PhaseData}\;3\) interface;
its remaining analytic circle, Jensen, and mixed-growth providers are
separate inputs.

These are statements about the reciprocal-seventh harmonic Hankel family.
It is distinct from both the Euler-transformed Hankel family and the
Bernoulli rational-pole determinant. A shared positive-measure or rank-one
argument does not identify their rational denominators.

The new results in this note have not been executed in Lean. No native
work result, final certification, database admission, or unconditional
irrationality follows from this paper derivation alone.

## 1. Identifying the actual source determinant

Write

\[
\xi=\zeta(7),\qquad
H_j^{(7)}=\sum_{a=1}^{j}a^{-7},\qquad H_0^{(7)}=0,
\]

and let \(H_n(X)\) be the \((n+1)\)-square matrix

\[
H_n(X)_{ij}=X-H_{i+j}^{(7)},\qquad 0\le i,j\le n.
\]

Thus the rational expression defined in the [generic source][receiver] is

\[
r_n=-\frac{\det H_n(0)}{\det H_n(1)-\det H_n(0)}.
\tag{R3}
\]

The source's [affine determinant theorem][affine] is already generic in
the exponent. The following positive-measure argument proves that its
slope at exponent seven is nonzero and identifies its actual root.

On \(0<t<1\), put

\[
d\nu_7(t)=\frac{(-\log t)^6}{720}\,dt,
\qquad
d\mu_7(t)=\frac{(-\log t)^6}{720(1-t)}\,dt.
\tag{R4}
\]

The substitution \(t=e^{-s}\) in the Gamma integral gives

\[
\int_0^1t^j\,d\nu_7(t)=(j+1)^{-7}.
\]

Expanding \((1-t)^{-1}\), applying Tonelli to nonnegative terms, and
using the convergent Dirichlet series at seven gives

\[
\int_0^1t^j\,d\mu_7(t)
=\sum_{a=0}^{\infty}(j+a+1)^{-7}
=\xi-H_j^{(7)}.
\tag{R5}
\]

In particular \(\mu_7\) is finite. Its density is strictly positive on
\((0,1)\), so its moment matrix

\[
M_n=H_n(\xi)
\]

is positive definite: for every nonzero real polynomial \(P\) of degree
at most \(n\), \(\int P^2d\mu_7>0\).

Let \(e=(1,\ldots,1)^{\mathsf T}\). The exact rank-one identity is

\[
H_n(X)=M_n+(X-\xi)ee^{\mathsf T}.
\]

The determinant lemma therefore gives

\[
\det H_n(X)=\det M_n
\left(1+(X-\xi)e^{\mathsf T}M_n^{-1}e\right).
\tag{R6}
\]

Both factors \(\det M_n\) and \(e^{\mathsf T}M_n^{-1}e\) are positive.
Hence the rational difference quotient in (R3) is nonzero, and the unique
root of this very determinant is

\[
\boxed{
r_n=\xi-\frac1{e^{\mathsf T}M_n^{-1}e}.
}
\tag{R7}
\]

No replacement approximant has been selected in this argument.

### The normalized reciprocal-seventh annihilator

There is a unique polynomial

\[
\Pi_n(t)=\sum_{i=0}^n d_{n,i}t^i\in\mathbb Q[t]
\]

satisfying

\[
\Pi_n(1)=1,
\qquad
\sum_{i=0}^n\frac{d_{n,i}}{(i+j+1)^7}=0
\quad(0\le j<n).
\tag{R8}
\]

Here is an elementary invertibility proof, including rationality. The
system has rational coefficients. If a polynomial \(P\) belongs to its
homogeneous kernel, then \(P(1)=0\), so \(P=(1-t)Q\) with
\(\deg Q<n\). The homogeneous moment equations imply

\[
0=\int P(t)Q(t)\,d\nu_7(t)
=\int(1-t)Q(t)^2\,d\nu_7(t).
\]

Strict positivity forces \(Q=0\). The square rational system is therefore
invertible and has a unique rational solution. For \(n=0\), take
\(\Pi_0=1\).

If \(P(1)=1\) and \(\deg P\le n\), then
\(P-\Pi_n=(1-t)Q\), \(\deg Q<n\). Since
\((1-t)d\mu_7=d\nu_7\), equation (R8) makes the cross term vanish:

\[
\int P^2d\mu_7
=\int\Pi_n^2d\mu_7+
\int(P-\Pi_n)^2d\mu_7.
\tag{R9}
\]

The same orthogonality applied to \(\Pi_n-1=(1-t)Q\) shows

\[
\int\Pi_n^2d\mu_7=\int\Pi_n d\mu_7
=\xi-\sum_{i=0}^n d_{n,i}H_i^{(7)}.
\]

The positive quadratic minimum in (R9), or directly the constrained
minimum for \(M_n\), now yields the exact actual-family identities

\[
\boxed{
r_n=\sum_{i=0}^n d_{n,i}H_i^{(7)},
\qquad
E_n:=\xi-r_n
=\min_{\substack{P\in\mathbb R[t],\ \deg P\le n\\P(1)=1}}
\int_0^1P(t)^2\,d\mu_7(t)>0.
}
\tag{R10}
\]

This is the reciprocal-seventh version of the method in the project's
[zeta-three global orthogonal spine][zeta3-global]. The exponent, endpoint
weight, and resulting rate must be recomputed at seven.

## 2. A finite beta-weight minimum

For nonnegative integers \(\alpha,\beta\), let

\[
\lambda_N^{\alpha,\beta}
=\min_{\substack{\deg P\le N\\P(1)=1}}
\int_0^1P(t)^2t^\alpha(1-t)^\beta\,dt.
\]

The exact formula needed below is

\[
\boxed{
\lambda_N^{\alpha,\beta}
=\frac{
\Gamma(\beta+1)\Gamma(\beta+2)
\Gamma(N+1)\Gamma(N+\alpha+1)}{
\Gamma(N+\beta+2)\Gamma(N+\alpha+\beta+2)}.
}
\tag{R11}
\]

For completeness, this follows by a finite orthogonal-basis computation.
Take shifted Jacobi polynomials
\(J_k(t)=P_k^{(\beta,\alpha)}(2t-1)\). Their endpoint values and squared
norms are

\[
J_k(1)=\frac{\Gamma(k+\beta+1)}{
\Gamma(\beta+1)\Gamma(k+1)},
\]

\[
h_k=\int_0^1J_k(t)^2t^\alpha(1-t)^\beta\,dt
=\frac{\Gamma(k+\beta+1)\Gamma(k+\alpha+1)}{
(2k+\alpha+\beta+1)\Gamma(k+\alpha+\beta+1)\Gamma(k+1)}.
\]

These are the standard Jacobi normalization formulas; see
[NIST DLMF 18.3][jacobi-norm] and [18.5][jacobi-formula].
For \(P=\sum c_kJ_k\), Cauchy--Schwarz gives

\[
1=P(1)^2\le
\left(\sum_{k=0}^Nc_k^2h_k\right)
\left(\sum_{k=0}^N\frac{J_k(1)^2}{h_k}\right).
\]

Equality is attained by coefficients proportional to \(J_k(1)/h_k\).
Thus \(\lambda_N^{\alpha,\beta}=K_N^{-1}\), where

\[
K_N=\sum_{k=0}^N
\frac{(2k+\alpha+\beta+1)
\Gamma(k+\beta+1)\Gamma(k+\alpha+\beta+1)}{
\Gamma(\beta+1)^2\Gamma(k+1)\Gamma(k+\alpha+1)}.
\]

This sum telescopes. If

\[
F_k=\frac{\Gamma(k+\beta+2)\Gamma(k+\alpha+\beta+2)}{
\Gamma(\beta+1)\Gamma(\beta+2)
\Gamma(k+1)\Gamma(k+\alpha+1)},
\]

then the displayed summand is \(F_k-F_{k-1}\) for \(k\ge1\), because

\[
(k+\beta+1)(k+\alpha+\beta+1)-k(k+\alpha)
=(\beta+1)(2k+\alpha+\beta+1).
\]

The \(k=0\) summand equals \(F_0\). Hence \(K_N=F_N\), proving
(R11). Only \((\alpha,\beta)=(0,5)\) and \((1,5)\) will be used.

## 3. Explicit two-sided error and the constant 120

For every \(0<t<1\),

\[
1-t<-\log t<\frac{1-t}{\sqrt t}.
\tag{R12}
\]

The first inequality follows by integrating \(1/u>1\) from \(t\) to
one. For the second, put \(t=e^{-s}\), \(s>0\), and use
\(s<2\sinh(s/2)\). Raising these positive inequalities to the sixth
power gives

\[
\frac{(1-t)^5}{720}
<\frac{(-\log t)^6}{720(1-t)}
<\frac{(1-t)^5}{720t^3}.
\tag{R13}
\]

The lower comparison, (R10), and (R11) imply

\[
E_n>\frac1{720}\lambda_n^{0,5}
=\frac{120}{[(n+1)(n+2)\cdots(n+6)]^2}.
\tag{R14}
\]

Strictness follows by applying the strict density inequality to the
nonzero minimizing polynomial \(\Pi_n\).

For the upper comparison, let \(n\ge2\), choose the minimizing polynomial
\(Q\) for \(\lambda_{n-2}^{1,5}\), and use the admissible trial polynomial
\(P(t)=t^2Q(t)\). Its degree is at most \(n\), and \(P(1)=1\).
The factor \(t^4\) makes the upper weight in (R13) integrable and leaves
the beta weight \(t(1-t)^5\). Therefore

\[
E_n<\frac1{720}\lambda_{n-2}^{1,5}
=\frac{120(n-2)!(n-1)!}{(n+4)!(n+5)!}.
\tag{R15}
\]

Equivalently, for every \(n\ge2\),

\[
\boxed{
\frac{120}{[(n+1)(n+2)\cdots(n+6)]^2}
<\zeta(7)-r_n
<\frac{120}{(n-1)(n+5)\prod_{j=0}^{4}(n+j)^2}.
}
\tag{R16}
\]

Both rational bounds multiplied by \(n^{12}\) tend to \(120\).
This proves (R1), including its constant, without a numerical fit or an
unproved asymptotic expansion.

A convenient uniform consequence is

\[
\boxed{0<E_n<240n^{-12}\qquad(n\ge1).}
\tag{R17}
\]

For \(n\ge2\), the upper denominator in (R16) is at least
\(n^{12}/2\). For \(n=1\), the test polynomial \(P=t\) gives
\(E_1\le\sum_{a=3}^{\infty}a^{-7}<\int_2^\infty x^{-7}dx<240\).

The determinant is affine in \(X\), even though its matrix size grows
with \(n\). Consequently the integer polynomial arising from its reduced
root has degree one. Its arithmetic test does not acquire a factor
\(B^{n+1}\) when a hypothetical rational value has denominator \(B\).

## 4. General prime-power dilation, specialized at seven

The block argument in the project's [cube-dilation note][cube-dilation]
uses the reciprocal exponent only in the scaling power. It extends to
every integer exponent \(s>1\), with \(p^3\) replaced by \(p^s\).
Here is the complete specialization needed for (R2).

For fixed \(m\ge1\), define rational matrices

\[
C_m=\bigl((i+j+1)^{-7}\bigr)_{0\le i,j<m},
\]

\[
A_m=\bigl((i+j+1)^{-7}\bigr)_{
\substack{0\le j<m\\0\le i\le m}},
\qquad
B_m=\begin{pmatrix}A_m\\1\ \cdots\ 1\end{pmatrix}.
\]

The rows of \(A_m\) are indexed by \(j\), and its columns by \(i\).
Let

\[
\Delta_m=\det C_m>0,\qquad S_m=\det B_m\ne0.
\]

The positivity of \(\Delta_m\) follows from the moment measure \(\nu_7\),
and \(S_m\ne0\) follows from the homogeneous-kernel argument in section 1.
Their rational denominators have prime factors at most \(2m\).

Fix a prime \(p\) such that

\[
p>2m,
\qquad
p\nmid\operatorname{num}(\Delta_m)\operatorname{num}(S_m).
\tag{R18}
\]

Thus both determinants are units in the localization
\(\mathbb Z_{(p)}=\{a/b:p\nmid b\}\). The excluded set is finite for
each fixed \(m\). Congruences below mean equality modulo
\(p^7\mathbb Z_{(p)}\).

The claims are

\[
\boxed{
\Pi_{mp}(X)\equiv\Pi_m(X^p)\pmod{p^7},
\qquad
p^7r_{mp}\equiv r_m\pmod{p^7}.
}
\tag{R19}
\]

In the first congruence all coefficients lie in \(\mathbb Z_{(p)}\).
In the second, \(p^7r_{mp}\) and \(r_m\) lie in this ring; \(r_{mp}\)
itself need not do so.

### Proof of coefficient dilation

Multiply every annihilation row of \(B_{mp}\) by \(p^7\), leaving its
normalization row unchanged. Call the resulting matrix \(\widehat B\).
Write

\[
i=tp+a,\qquad j=up+b,\qquad 0\le a,b<p.
\]

Then \(p\mid i+j+1\) exactly when \(a+b+1=p\). In this case

\[
\frac{p^7}{(i+j+1)^7}=\frac1{(t+u+1)^7},
\]

with \(1\le t+u+1\le2m<p\). For every nonmatching residue pair, the
entry belongs to \(p^7\mathbb Z_{(p)}\).

There are \(m+1\) columns with residue \(a=0\), and \(m\) columns
for each other residue. Each residue class of rows has \(m\) members.
After matching row residue \(b=p-1-a\) with column residue \(a\), the
annihilation part therefore consists, modulo \(p^7\), of one rectangular
block \(A_m\) and \(p-1\) square blocks \(C_m\).

Appending the normalization row and placing the rectangular block last
gives a block triangular matrix with diagonal blocks
\(C_m,\ldots,C_m,B_m\). Its determinant modulo \(p\) is, up to sign,
\(\Delta_m^{p-1}S_m\), a unit. Hence \(\widehat B\) is invertible over
\(\mathbb Z_{(p)}\).

This first proves that the actual solution \(d_{mp}\) is locally integral;
it is not legitimate to reduce unknown rational coefficients before this
step. Embed \(d_m\) in the columns whose indices are multiples of \(p\),
putting zeros in the other columns. The embedded vector satisfies the
scaled system modulo \(p^7\), and its normalization is exactly one.
Multiplication by \(\widehat B^{-1}\) gives the coefficient congruence
in (R19).

### Proof of the root readout

For every \(i\le mp\), split the harmonic sum into multiples of \(p\)
and nonmultiples:

\[
p^7H_i^{(7)}
=H_{\lfloor i/p\rfloor}^{(7)}
+p^7\sum_{\substack{1\le a\le i\\p\nmid a}}a^{-7}.
\tag{R20}
\]

All terms on the right are locally integral, since
\(\lfloor i/p\rfloor\le m<p\). Insert the coefficient congruence from
(R19) into the exact readout (R10), and then use (R20). This gives

\[
p^7r_{mp}
\equiv\sum_{t=0}^m d_{m,t}H_t^{(7)}
=r_m\pmod{p^7},
\]

as asserted. Replacing seven throughout by any integer \(s>1\), with
the corresponding positive reciprocal-power moment measure, proves the
general \(p^s\) transfer.

### The exact exceptional primes at the first anchor

For \(m=1\), the system is elementary:

\[
\Pi_1(t)=\frac{-1+128t}{127},
\qquad r_1=\frac{128}{127},
\qquad \Delta_1=1,
\qquad S_1=\frac{127}{128}.
\tag{R21}
\]

Thus (R18) holds for every odd prime \(p\ne127\). For these primes
\(r_1\) is a unit in \(\mathbb Z_{(p)}\), so (R19) implies

\[
v_p(r_p)=-7,
\qquad
\boxed{v_p\!\left(\operatorname{den}(r_p)\right)=7.}
\tag{R22}
\]

In particular the primes three, five, and seven are included. No
assumption \(p>7\) occurs here. The primes two and 127 are excluded from
this argument; it makes no assertion about their exceptional valuations.

## 5. The precise degree-one arithmetic frontier

Write the actual reduced fraction as

\[
r_n=\frac{a_n}{q_n},\qquad
a_n\in\mathbb Z,\ q_n\in\mathbb N_{>0},\ \gcd(a_n,q_n)=1.
\]

Its primitive integer polynomial is \(q_nX-a_n\). Equation (R1) gives,
along every sequence of indices \(n_j\to\infty\),

\[
q_n(\xi-r_n)
=\frac{q_n}{n^{12}}\left(n^{12}E_n\right),
\qquad n^{12}E_n\longrightarrow120.
\tag{R23}
\]

Therefore

\[
\boxed{
q_n(\xi-r_n)\to0
\quad\Longleftrightarrow\quad
q_n/n^{12}\to0
}
\tag{R24}
\]

along any such chosen sequence. Either condition implies irrationality:
if \(\xi=A/B\) with \(B>0\), then
\(Bq_nE_n=Aq_n-Ba_n\) is a strictly positive integer and cannot tend to
zero. It is enough to have a subsequence, or equivalently
\(\liminf_{n\to\infty}q_n/n^{12}=0\); an all-index estimate is not
required.

On the good primes in (R22), write

\[
q_p=p^7u_p,\qquad u_p\in\mathbb N_{>0},\qquad p\nmid u_p.
\]

Then the equivalent cofinal target becomes

\[
\boxed{
q_p(\xi-r_p)\to0
\quad\Longleftrightarrow\quad
q_p/p^{12}\to0
\quad\Longleftrightarrow\quad
u_p/p^5\to0.
}
\tag{R25}
\]

Again, convergence is only needed along an unbounded chosen subsequence
of good primes. Equivalently, a zero liminf of \(u_p/p^5\) would suffice.
This is a sufficient unresolved denominator/content frontier. The
prime-dilation theorem provides the exact factor \(p^7\); it provides no
upper bound on the coprime residual factor \(u_p\).

In particular \(u_p\) is not a universal harmonic clearing denominator.
Root denominators can acquire factors from the rational determinant
slope, as well as cancel factors through its primitive coefficient
content. A bound for \(\operatorname{lcm}(1,\ldots,2p)^7\) alone is
not a bound of the required form for \(u_p\).

### A finite rational certificate once the actual denominator is known

For \(n\ge2\), set

\[
U_n=\frac{120(n-2)!(n-1)!}{(n+4)!(n+5)!}\in\mathbb Q_{>0}.
\]

Given an integer denominator bound \(B\ge1\), the entirely rational
inequality

\[
\boxed{Bq_nU_n\le1}
\tag{R26}
\]

certifies that \(\xi\) is not a rational of positive denominator at most
\(B\). Indeed, for any such rational \(A/b\), \(0<b\le B\), one would
have the positive integer
\(bq_nE_n< bq_nU_n\le1\). This proves the claimed exclusion.

The finite certificate consists of the exact rational determinant root,
its reduced denominator, the rational upper bound, and inequality (R26).
To exclude every rational denominator, certificates must be supplied for
arbitrarily large \(B\). A single finite certificate cannot do that.

## 6. Matching the existing phase interface at exponent seven

The [generic receiver][receiver] fixes

\[
N_m=2^m,\qquad C_m=(\lfloor\sqrt m\rfloor)!,
\]

and at \(k=3\) requires conductor primes satisfying

\[
N_m^{12}<p_m<2N_m^{12}\qquad(m>0).
\tag{R27}
\]

Assume an exact prime-supply provider with these bounds has been supplied;
choose any prime at \(m=0\). The actual root and (R17) give an explicit
construction of all the rounding and phase-error data.

Define the integer

\[
b_m=\left\lfloor p_mC_mr_{N_m}\right\rfloor,
\qquad
a_m=\begin{cases}
b_m-1,&p_m\mid b_m,\\
b_m,&p_m\nmid b_m.
\end{cases}
\tag{R28}
\]

Because \(p_m\ge2\), the adjusted numerator is always nonprincipal:
\(p_m\nmid a_m\). It also satisfies

\[
0\le C_mr_{N_m}-\frac{a_m}{p_m}<\frac2{p_m}.
\tag{R29}
\]

Since \(r_{N_m}<\xi\), equations (R17) and (R27) imply, for \(m>0\),

\[
\left|\frac{a_m}{p_m}-C_m\xi\right|
<\frac2{p_m}+\frac{240C_m}{N_m^{12}}
<\frac{2+480C_m}{p_m}.
\tag{R30}
\]

The factorial scale grows subexponentially in \(m\). For sufficiently
large \(m\),

\[
\log C_m
\le\lfloor\sqrt m\rfloor\log\lfloor\sqrt m\rfloor
\le\tfrac12\sqrt m\log m=o(m).
\]

Meanwhile \(\log p_m>12m\log2\). Thus, for each \(\varepsilon>0\),
eventually \(2+480C_m\le p_m^\varepsilon\). Equation (R30) yields the
precise phase-error quantifier required by the source:

\[
\forall\varepsilon>0\ \exists M\ \forall m\ge M,
\qquad
\left|\frac{a_m}{p_m}-C_m\xi\right|
\le p_m^{-1+\varepsilon}.
\tag{R31}
\]

The clearing field is elementary: for a rational \(A/B\) with \(B>0\),
whenever \(\lfloor\sqrt m\rfloor\ge B\), the integer \(B\) divides
\(C_m\), so \(C_mA/B\) is an integer. The slope and strict-below fields
follow from (R6)--(R10). Together with the supplied primes, these facts
give a paper construction of the source's \(\texttt{PhaseData}\;3\).

### The precise use of the standing AHVR principal prime estimate

If the standing principal AHVR estimate gives

\[
\psi(T)=T+O\!\left(\sqrt T\log^2(2T)\right),
\]

the elementary bound for higher prime powers gives
\(\psi(T)-\vartheta(T)=O(\sqrt T\log^2(2T))\). Therefore

\[
\vartheta(2T)-\vartheta(T)
=T+O\!\left(\sqrt T\log^2(2T)\right)>0
\]

for all sufficiently large \(T\). This supplies a prime in \((T,2T]\).
At \(T=N_m^{12}=2^{12m}\), \(m>0\), the upper endpoint \(2T\) is
composite, so it supplies (R27) eventually. To inhabit the source's exact
all-index interface, the remaining finite conductor intervals require
finite prime certificates or an existing all-index prime provider.
No ordinary prime number theorem is being substituted for that provider.

This use of AHVR supplies conductors. It does not estimate \(q_n\) or
\(u_p\). The prime \(p_m\) used as a phase conductor and the prime index
\(p\) in the dilation theorem play different roles.

### Why phase construction is not irrationality closure

The rounding argument is fully compatible with a hypothetical rational
value \(\xi=A/B\). After factorial clearing, \(C_m\xi\) would be an
integer, and (R31) would say that the nonprincipal rational phase is near
that integer. This is precisely the source's
\(\texttt{nearPrincipal\_of\_not\_irrational}\) implication; it is not a
contradiction by itself.

The separate \(\texttt{CircleRealization}\), \(\texttt{JensenInput}\), and
\(\texttt{HVRMixedPacket}\) inputs remain necessary for that receiver's
conditional conclusion. This note neither constructs those providers nor
infers the residual-denominator bound (R25) from phase rounding.

## 7. Transfer map and evidence boundary

| Project input | Transfer established on paper here | Remaining task |
|---|---|---|
| Generic actual harmonic determinant and exponent-generic affine theorem | Exact seventh-power Christoffel identity (R10) | Formal positive-moment adapter at seven |
| Zeta-three endpoint comparison method | Explicit seventh-power bounds (R16) and limit 120 | Formal beta-weight and integral comparison adapter |
| Zeta-three block dilation | General \(p^s\) principle; exact \(p^7\) factor (R22) | Formal local-ring block adapter; no residual bound follows |
| Existing degree-one integer lattice argument | Finite rational exclusion certificate (R26) | Cofinal supply of small actual reduced denominators |
| Standing AHVR principal prime estimate plus finite conductor supply | Paper \(\texttt{PhaseData}\;3\) construction | Formal adapter and separate circle/Jensen/mixed-growth providers |
| Bernoulli rational-pole and Euler moment constructions | Shared positive-moment/rank-one method only | Their actual entries, spaces, and denominators must be identified separately |

The new arithmetic target is now precise:

\[
\boxed{
\text{Find odd primes }p_j\to\infty,\ p_j\ne127,
\text{ with }u_{p_j}/p_j^5\to0.
}
\]

The exact analytic decay and the \(p^7\) denominator factor are supplied
by the arguments above. The displayed cofinal upper bound is not.

An independent read-only review checked the exact source-family match,
the finite Jacobi calculation and constant 120, the local-ring dilation
argument and exceptional primes, and the phase-interface quantifiers.
It requested the explicit \(n_j\to\infty\) wording used above and found
no substantive defect. This is static mathematical review, not a native
work pass or a kernel check.

No Lean, Lake, kernel execution, numerical pilot, explicit hashing,
runtime/CI query, source publication, or new native request was used in
preparing this note. Its paper proofs are reviewable mathematical
candidates, without promotion of any existing source-bound evidence.

## Sources

All project sources were inspected at
\(\texttt{1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf}\).

- [Generic actual determinant, phase data, and conditional receiver][receiver].
- [Exponent-generic determinant affinity][affine].
- [Zeta-three normalized-annihilator existence][annihilator].
- [Zeta-three global orthogonal asymptotic spine][zeta3-global].
- [Zeta-three anchored arithmetic spine][anchored].
- [Zeta-three cube-dilation and anchored family][cube-dilation].
- [Zeta-three Euler arithmetic normal form][euler-normal].
- [Zeta-three Richardson denominator obstruction][richardson].
- [Zeta-three fixed-filter dilation limitation][fixed-filter].
- [NIST DLMF Jacobi normalization][jacobi-norm] and [explicit forms][jacobi-formula].

[receiver]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional.lean
[affine]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta3AffineDeterminant.lean
[annihilator]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta3AnnihilatorExistence.lean
[zeta3-global]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md
[anchored]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA3_ANCHORED_ARITHMETIC_SPINE.md
[cube-dilation]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA3_CUBE_DILATION_ANCHORED_FAMILY.md
[euler-normal]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA3_EULER_ARITHMETIC_NORMAL_FORM.md
[richardson]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA3_RICHARDSON_DENOMINATOR_OBSTRUCTION.md
[fixed-filter]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA3_FIXED_FILTER_DILATION_LIMIT.md
[jacobi-norm]: https://dlmf.nist.gov/18.3
[jacobi-formula]: https://dlmf.nist.gov/18.5
