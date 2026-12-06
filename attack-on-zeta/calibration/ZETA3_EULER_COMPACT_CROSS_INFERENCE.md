# Compact Euler moments, reflected roots, and exponential prime cancellation

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Status and principal results

This note transfers the positive Euler-moment construction for zeta(7)
to zeta(3), identifies its zero-shift roots exactly, and combines them
with the actual reciprocal-cube dilation theorem. The new conclusions
below are paper proofs. They are not new native-admitted Lean endpoints.

The source inspection is pinned to randogelist/attack-on-stokes at
1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf. No later branch state is
assumed. The relevant generic positive-matrix theorems already have
native intermediate work evidence; the precise distinction is in
Section 10.

The principal conclusions are:

1. The zeta(3) Euler tails are moments of an explicitly positive measure
   supported on (0,1/2). Its rational determinant roots have an exact
   minimum interpretation and a geometric Chebyshev bound.
2. At shift zero these roots are **exactly the existing reflected
   readouts** of the original reciprocal-cube annihilator. This is a
   change of readout, not an exponential bound for the original roots.
3. The explicit rational sequence
   \[
   \mathcal S_n=
   \frac{99873\widetilde r_n-98504\widetilde r_{2n}}{1369}
   \]
   has strictly positive error of exact exponential root rate
   \((3+2\sqrt2)^{-2}\). For every prime outside an explicit finite set,
   its reduced denominator is prime to that prime.
4. The known prime-cube cancellation does not make the natural
   unreduced integer form small. A separate calculation shows why the
   explicit Euler-Chebyshev trial's own integer normalization also
   consumes its apparent analytic gain.

No full reduced-denominator bound, cofinal arithmetic admission, or
independent irrationality proof is supplied.

## 1. The unchanged cube polynomial

Use the actual normalized reciprocal-cube annihilator
\[
p_n(t)=\sum_{i=0}^n d_{n,i}t^i,\qquad
p_n(1)=1,\qquad
\sum_{i=0}^n\frac{d_{n,i}}{(i+j+1)^3}=0
\quad(0\le j<n).
\tag{1.1}
\]
Its existence and its relation to the original rational determinant
root are established in
[Zeta3AnnihilatorExistence.lean](../OddZetaConditional/Zeta3AnnihilatorExistence.lean).
Put
\[
d\nu(t)=\frac12\log^2t\,dt,\qquad 0<t<1.
\]
Then
\[
\int_0^1t^k\,d\nu(t)=(k+1)^{-3},\qquad
\int_0^1t^jp_n(t)\,d\nu(t)=0\quad(j<n).
\tag{1.2}
\]

The original readout is
\[
r_n=\sum_{i=0}^nd_{n,i}H_i,\qquad
H_i=\sum_{a=1}^i a^{-3}.
\tag{1.3}
\]
Its error is asymptotic to \(n^{-4}\). The original anchored Richardson
family in
[the cube-dilation note](ZETA3_CUBE_DILATION_ANCHORED_FAMILY.md)
has positive error of order \(n^{-5}\).

The reflected readout, already derived in
[the negative-evaluation note](ZETA3_NEGATIVE_EVALUATION_AND_BLOCK_OBSTRUCTION.md),
is
\[
h_i^-=\sum_{a=1}^i(-1)^{a-1}a^{-3},\qquad
\widetilde r_n=
\frac43
\frac{\sum_{i=0}^n(-1)^id_{n,i}h_i^-}{p_n(-1)}.
\tag{1.4}
\]
Here \(p_n(-1)\ne0\): if \(p_n=(1+t)v\), orthogonality would give
\(\int(1+t)v^2\,d\nu=0\), contradicting positivity.

Write \(\widetilde E_n=\zeta(3)-\widetilde r_n\). The exact identities
needed below are
\[
\widetilde E_n=
\frac4{3p_n(-1)^2}
\int_0^1\frac{p_n(t)^2}{1+t}\,d\nu(t)>0,
\qquad
\widetilde r_{n+1}>\widetilde r_n.
\tag{1.5}
\]
The strict increment has a finite rational quadratic-form proof in
the negative-evaluation note; it does not use irrationality.

## 2. Positive compact Euler moments for zeta(3)

Define rational finite differences and partial sums by
\[
b_j=\sum_{k=0}^j(-1)^k\binom jk(k+1)^{-3}
    =\int_0^1(1-t)^j\,d\nu(t),
\]
\[
L_J=\frac43\sum_{j=0}^{J-1}\frac{b_j}{2^{j+1}},
\qquad L_0=0.
\tag{2.1}
\]
The factor is \(4/3\), because
\[
\eta(3)=\int_0^1\frac{d\nu(t)}{1+t}=\frac34\zeta(3).
\]
The zeta(7) factor \(64/63\) must not be copied into this construction.

A finite geometric sum gives the exact identity
\[
\frac1{1+t}
-\sum_{j=0}^{J-1}\frac{(1-t)^j}{2^{j+1}}
=\frac1{1+t}\left(\frac{1-t}{2}\right)^J.
\tag{2.2}
\]
Consequently, after setting \(y=(1-t)/2\),
\[
\boxed{\zeta(3)-L_J=\int_0^{1/2}y^J\,d\tau(y),}
\qquad
\boxed{d\tau(y)=\frac23
\frac{\log^2(1-2y)}{1-y}\,dy.}
\tag{2.3}
\]
The density is strictly positive in the open interval and integrable
at both endpoints. In particular \(\tau((0,1/2))=\zeta(3)\).
All moments in (2.3) are finite. Also
\[
0<\zeta(3)-L_J<\frac4{3\,2^J}.
\tag{2.4}
\]
For example, (2.4) follows directly from (2.2), since
\(\int d\nu/(1+t)=\eta(3)<\int d\nu=1\).

This is the same positive Euler-tail mechanism as the pinned
[Zeta7EulerEnclosure.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerEnclosure.lean),
with the cube moment and its correct eta factor substituted.

## 3. Rational determinant roots and the minimum

For \(J,m\ge0\), form the rational determinant pencil
\[
\Phi_{J,m}(X)=\det[X-L_{J+i+j}]_{0\le i,j\le m}.
\tag{3.1}
\]
Let \(H_{J,m}\) have entries
\[
(H_{J,m})_{ij}=\zeta(3)-L_{J+i+j}
 =\int_0^{1/2}y^{J+i+j}\,d\tau(y).
\]
It is positive definite: a nonzero polynomial has positive squared
integral against the positive density \(y^Jd\tau\).

For the vector of ones \(u\), put \(c=u^TH_{J,m}^{-1}u>0\).
The rank-one determinant identity yields
\[
\Phi_{J,m}(X)=\det H_{J,m}\,[1+(X-\zeta(3))c].
\tag{3.2}
\]
Its slope is positive, so it has a well-defined rational root
\[
\rho_{J,m}=-\frac{\Phi_{J,m}(0)}
{\Phi_{J,m}(1)-\Phi_{J,m}(0)}.
\]
Quadratic completion gives
\[
\boxed{
0<\zeta(3)-\rho_{J,m}
=\frac1c
=\min_{\substack{\deg q\le m\\q(1)=1}}
\int_0^{1/2}y^Jq(y)^2\,d\tau(y).
}
\tag{3.3}
\]
This is a constructed positive-moment theorem, without a denominator
or irrationality premise.

The abstract matrix steps in (3.2) and (3.3) are exactly the scope of
the existing generic PositiveRankOneDeterminant and
PositiveQuadraticMinimum native theorems. The present paper derivation
does not assert that their new zeta(3) measure adapter has been
formalized or submitted.

### Chebyshev trial and adjacent shifts

Let \(T_m\) be the Chebyshev polynomial, and set
\[
C_m=T_m(3),\qquad
q_m(y)=\frac{T_m(4y-1)}{C_m}.
\]
Then \(q_m(1)=1\) and \(|q_m(y)|\le C_m^{-1}\) on \([0,1/2]\).
Thus, with \(\lambda=3+2\sqrt2\),
\[
0<\zeta(3)-\rho_{J,m}
\le\frac{\zeta(3)-L_J}{C_m^2}
<\frac4{3\,2^JC_m^2}
<\frac{16}{3}\,2^{-J}\lambda^{-2m}.
\tag{3.4}
\]
Here \(C_m=(\lambda^m+\lambda^{-m})/2\) is a positive integer.

Use an attained minimizer at shift \(J\) as a trial at shift \(J+1\).
Since \(0<y<1/2\), the nonzero squared integrand gives
\[
0<\zeta(3)-\rho_{J+1,m}
<\frac12(\zeta(3)-\rho_{J,m}).
\tag{3.5}
\]
In particular
\[
\rho_{J+1,m}<\zeta(3)
<2\rho_{J+1,m}-\rho_{J,m}.
\tag{3.6}
\]
This supplies an actual rational interval at every finite index. It
does not prove that the intervals beat their reduced denominators
cofinally.

## 4. Exact identification at zero shift

The pushforward calculation in (2.3) gives
\[
\int_0^{1/2}q(y)^2\,d\tau(y)
=\frac43\int_0^1\frac{q((1-t)/2)^2}{1+t}\,d\nu(t).
\tag{4.1}
\]
Under \(u(t)=q((1-t)/2)\), the condition \(q(1)=1\) becomes
\(u(-1)=1\). This substitution is a bijection on polynomials of degree
at most \(m\).

The unique minimizer on the right is \(p_m(t)/p_m(-1)\). Indeed, write
\[
u(t)-\frac{p_m(t)}{p_m(-1)}=(1+t)v(t),\qquad \deg v<m.
\]
The cross term in the weighted squared integral is a constant multiple
of \(\int p_mv\,d\nu=0\). The remaining square is nonnegative, with
equality only for the zero polynomial.

Therefore the actual minimizer in (3.3), for \(J=0\), is
\[
q(y)=\frac{p_m(1-2y)}{p_m(-1)}.
\]
Comparison with (1.5) proves the exact cross-identification
\[
\boxed{\rho_{0,m}=\widetilde r_m.}
\tag{4.2}
\]

This explains both the gain and its scope. The compact Euler variable
puts the normalization point \(1\) outside the support \([0,1/2]\).
In the original variable this is evaluation at \(-1\), outside
\([0,1]\). The original determinant normalizes at \(+1\), an endpoint
of its support, and retains its quartic error.

For \(J>0\), the analogous ordinary orthogonality weight is
\((1-t)^Jd\nu(t)\). Its degree-\(m\) polynomial need not equal \(p_m\).
Thus (4.2) is specifically the zero-shift identity; this note does not
silently identify all shifted roots with the original sequence.

| Rational family | Exact relationship | Proven analytic scale |
| --- | --- | --- |
| Original \(r_n\) | Readout (1.3) of \(p_n\) | Error asymptotic to \(n^{-4}\) |
| Original anchored Richardson \(T_n\) | Fixed combination of \(r_n,r_{2n},r_{4n}\) | Positive error of order \(n^{-5}\) |
| Euler \(\rho_{0,n}\) | Exactly \(\widetilde r_n\), a different readout of the same \(p_n\) | Exponential root rate \(\lambda^{-2}\) |
| Euler \(\rho_{J,n}\), \(J>0\) | Shifted positive moment problem | Bound (3.4) |
| New \(\mathcal S_n\) | Fixed combination of \(\widetilde r_n,\widetilde r_{2n}\) | Same exponential root rate, with prime-cube cancellation |

No fixed scalar formula taking only \(r_n\), or only \(T_n\), to
\(\widetilde r_n\) is asserted.

## 5. The direct Chebyshev trial has a clearing obstruction

The geometric minimum bound alone does not measure integer-form size.
Here the cost can be calculated for the actual explicit trial.

Put
\[
P_m(y)=T_m(4y-1)=\sum_{i=0}^mp_i y^i\in\mathbb Z[y],
\quad C_m=P_m(1),\quad N=J+2m,
\]
\[
\ell_N=\operatorname{lcm}(1,\ldots,N),\quad \ell_0=1,\qquad
G_N=3\cdot2^N\ell_N^3.
\tag{5.1}
\]
For every \(k\le N\), \(G_NL_k\) is an integer. In fact, the summand
with index \(j<k\) in (2.1) has cube denominators at most \(k\), and
its power-of-two denominator divides \(2^k\).

The rational trial readout is
\[
\beta_{J,m}=\frac1{C_m^2}
\sum_{i,j=0}^m p_ip_j L_{J+i+j}.
\]
Because \(\sum_i p_i=C_m\), its exact positive form is
\[
\begin{aligned}
Z_{J,m}
&=G_NC_m^2\zeta(3)
 -G_N\sum_{i,j=0}^m p_ip_jL_{J+i+j}\\
&=G_N\int_0^{1/2}y^JP_m(y)^2\,d\tau(y)>0.
\end{aligned}
\tag{5.2}
\]
Both coefficients in the first line are integers. The normalizer
\(C_m^2\) responsible for the small normalized error has disappeared
from the second line.

There is a uniform lower bound, even if the shift grows. On
\([1/8,3/8]\), the density of \(\tau\) is at least \(1/24\), since
\[
-\log(1-2y)\ge2y\ge1/4,\qquad (1-y)^{-1}\ge1.
\]
Set \(y=(1+\cos\theta)/4\), with
\(\pi/3\le\theta\le2\pi/3\). On this interval
\(|dy|=(\sin\theta/4)d\theta\ge d\theta/8\), while
\(P_m(y)=\cos(m\theta)\) and \(y^J\ge8^{-J}\).
For \(m\ge1\),
\[
\int_{\pi/3}^{2\pi/3}\cos^2(m\theta)\,d\theta
\ge\frac{\pi}{6}-\frac1{2m}
\ge\frac{\pi-3}{6}.
\]
For \(m=0\) the same lower bound holds directly. Hence
\[
\int_0^{1/2}y^JP_m(y)^2\,d\tau(y)
\ge c_0\,8^{-J},\qquad c_0=\frac{\pi-3}{1152}>0.
\tag{5.3}
\]
Using the elementary bound \(\ell_N\ge2^{N-1}\), for \(N\ge1\),
gives
\[
\boxed{
Z_{J,m}\ge3c_0\,2^{J+8m-3}.
}
\tag{5.4}
\]
Thus this specified unreduced trial form diverges along every sequence
with \(J+m\to\infty\).

This theorem concerns the explicit trial readout \(\beta_{J,m}\) and
the specified clearing factor \(G_NC_m^2\). It does not show that the
reduced denominator of \(\beta_{J,m}\) has the same size, and does not
give an impossibility theorem for the determinant minimum
\(\rho_{J,m}\). It does rule out treating the Chebyshev error bound as
an integer-form estimate without accounting for its normalization.

## 6. Cube dilation transfers to the reflected readout

For a prime \(p\), write \(R=\mathbb Z_{(p)}\).
The actual cube-dilation theorem in
[the dilation note, Section 2](ZETA3_CUBE_DILATION_ANCHORED_FAMILY.md)
uses
\[
A_m=((i+j+1)^{-3})_{\substack{0\le j<m\\0\le i\le m}},
\quad
C_m^{\rm cube}=((i+j+1)^{-3})_{0\le i,j<m},
\]
\[
B_m=\begin{pmatrix}A_m\\1\ \cdots\ 1\end{pmatrix},
\quad \Delta_m=\det C_m^{\rm cube},\quad S_m=\det B_m.
\]
The superscript here distinguishes the cube matrix from the Chebyshev
integer \(C_m=T_m(3)\).

If \(p>2m\) and \(\Delta_m,S_m\) are units of \(R\), that theorem proves
that all coefficients of \(p_{mp}\) lie in \(R\), and
\[
p_{mp}(t)\equiv p_m(t^p)\pmod{p^3}
\tag{6.1}
\]
coefficientwise. Its proof constructs an invertible scaled
normalization matrix over \(R\), so coefficient integrality is
established before reduction.

Assume also that \(p\ne3\) and \(p_m(-1)\) is a unit. The prime is odd.
Evaluating (6.1) at \(-1\) gives
\[
p_{mp}(-1)\equiv p_m(-1)\pmod{p^3},
\]
so \(p_{mp}(-1)\) is a unit as well.

For \(i\le mp\), splitting the alternating harmonic sum into multiples
and nonmultiples of \(p\) gives
\[
p^3h_i^-
=h_{\lfloor i/p\rfloor}^-
 +p^3\sum_{\substack{1\le a\le i\\p\nmid a}}
 \frac{(-1)^{a-1}}{a^3}.
\tag{6.2}
\]
Here \((-1)^{ph-1}=(-1)^{h-1}\), and all terms on the right belong
to \(R\). Inserting (6.1) and (6.2) into the finite readout (1.4)
therefore proves
\[
\boxed{
p^3\widetilde r_{mp}\in R,\qquad
p^3\widetilde r_{mp}\equiv\widetilde r_m\pmod{p^3}.
}
\tag{6.3}
\]
This transfers the actual prime-cube information to the exponential
sequence. It uses no estimate for a reduced denominator.

### A specified finite exceptional set

For a fixed \(m\ge1\), it suffices to exclude
\[
\mathcal E_m^-=
\left\{
p\text{ prime}:
\ p\le\max(2m,3)
\ \text{or}\
p\mid\left|
\operatorname{num}(\Delta_m)
\operatorname{num}(S_m)
\operatorname{num}(p_m(-1))
\right|
\right\}.
\tag{6.4}
\]
All three rational numbers are nonzero. Their relevant denominators
are units once the displayed conditions hold: the matrix entries
have denominators supported at primes at most \(2m\), and the
normalized coefficient vector is obtained by inverting \(B_m\).
Thus (6.4) is an explicit finite sufficient set, not a claimed minimal
set.

## 7. A constructed exponential family with prime cancellation

The first two reflected values are
\[
A=\widetilde r_1=\frac{32}{27},
\qquad
B=\widetilde r_2=\frac{14796}{12313},
\qquad
B-A=\frac{5476}{332451}>0.
\tag{7.1}
\]
They follow, without any zeta approximation, from
\[
p_1(t)=\frac{-1+8t}{7},\qquad
p_2(t)=\frac{217-4104t+7992t^2}{4105}
\]
and (1.4).

Define
\[
\boxed{
\mathcal S_n=
\frac{B\widetilde r_n-A\widetilde r_{2n}}{B-A}
=\frac{99873\widetilde r_n-98504\widetilde r_{2n}}{1369}.
}
\tag{7.2}
\]
The weights sum to one, and their anchored readout cancels:
\[
99873-98504=1369,\qquad
99873\widetilde r_1-98504\widetilde r_2=0.
\tag{7.3}
\]
In particular \(\mathcal S_1=0\).

Strict monotonicity of the reflected roots gives
\[
\boxed{
0<\widetilde E_n
<\zeta(3)-\mathcal S_n
<\frac{99873}{1369}\widetilde E_n
\qquad(n\ge1).
}
\tag{7.4}
\]
Indeed, its middle error is
\[
\frac{99873\widetilde E_n-98504\widetilde E_{2n}}{1369},
\]
and \(0<\widetilde E_{2n}<\widetilde E_n\).

The existing
[global orthogonal note, Section 6](ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md)
proves the quantitative bounds
\[
\frac{\lambda^{-2n}}{294912n^9}
\le\widetilde E_n
<\frac{16}{3}\lambda^{-2n},
\qquad \lambda=3+2\sqrt2.
\]
Consequently the new family satisfies
\[
\boxed{
\frac{\lambda^{-2n}}{294912n^9}
<\zeta(3)-\mathcal S_n
<390\lambda^{-2n}
\qquad(n\ge1),
}
\tag{7.5}
\]
\[
\boxed{
\lim_{n\to\infty}
(\zeta(3)-\mathcal S_n)^{1/n}=\lambda^{-2}.
}
\tag{7.6}
\]
The numerical constant is an exact rational comparison:
\((99873/1369)(16/3)<390\).
No asymptotic prefactor is asserted.

There are no other zero values at positive integer indices. For
\(n\ge2\), \(\lambda>5\) gives
\[
\zeta(3)-\mathcal S_n<390\lambda^{-4}<1<\zeta(3),
\]
and therefore
\[
\boxed{\mathcal S_1=0,\qquad \mathcal S_n>0\quad(n\ge2).}
\tag{7.7}
\]

### Explicit good primes and denominator divisibility

For the two anchor orders,
\[
\Delta_1=1,\quad S_1=\frac78,\quad p_1(-1)=-\frac97,
\]
\[
\Delta_2=\frac{37}{1728},\quad
S_2=\frac{4105}{373248},\quad
p_2(-1)=\frac{12313}{4105}.
\]
Thus a sufficient finite bad-prime set for the construction is
\[
\boxed{
\mathcal E=
\{p\text{ prime}:p\le4\ \text{or}\ p\mid7\cdot37\cdot4105\cdot12313\}.
}
\tag{7.8}
\]
The denominator \(1369=37^2\) of the weights is covered by this set.

For every \(p\notin\mathcal E\), applying (6.3) with \(m=1,2\)
and then (7.3) gives
\[
p^3\mathcal S_p\equiv0\pmod{p^3},
\qquad\boxed{\mathcal S_p\in\mathbb Z_{(p)}.}
\tag{7.9}
\]
Let \(\widetilde q_n=\operatorname{den}(\widetilde r_n)\) and
\(q_n^{\mathcal S}=\operatorname{den}(\mathcal S_n)\) denote positive
reduced denominators. Rational addition first gives, for every \(n\),
\[
q_n^{\mathcal S}\mid
1369\,\operatorname{lcm}(\widetilde q_n,\widetilde q_{2n}).
\tag{7.10}
\]
At a good prime \(p\), (6.3) with \(m=1\) shows that
\(p^3\widetilde r_p\) is a unit: its residue equals \(32/27\),
which is a unit for \(p>4\). Hence
\[
v_p(\widetilde q_p)=3.
\]
For \(m=2\), (6.3) gives \(v_p(\widetilde q_{2p})\le3\).
The least common multiple in (7.10) therefore has exact p-exponent
three. Since \(q_p^{\mathcal S}\) is prime to \(p\), (7.10) sharpens to
\[
\boxed{
q_p^{\mathcal S}\mid
\frac{1369\,\operatorname{lcm}(\widetilde q_p,\widetilde q_{2p})}{p^3}
\qquad(p\notin\mathcal E).
}
\tag{7.11}
\]

There is also a precise fixed-cofactor boundary. For any fixed
\(k\ge1\), outside a finite prime set depending on \(k\), the same
argument applied at orders \(k,2k\) gives
\[
p^3\mathcal S_{kp}\equiv\mathcal S_k\pmod{p^3}.
\tag{7.12}
\]
For \(k\ge2\), the nonzero rational \(\mathcal S_k\) is a unit at all
but finitely many primes. Thus the reduced denominator of
\(\mathcal S_{kp}\) has exact p-exponent three there. The complete
prime-cube cancellation in this fixed filter occurs cofinally in the
class \(k=1\), precisely because that anchor vanishes.

## 8. What the prime saving does and does not solve

Choose the primitive integer coefficient polynomial \(A_n\)
proportional to \(p_n\), with \(M_n=A_n(-1)>0\), and put
\[
D_n=3\ell_n^3M_n,\qquad
\widetilde r_n=\frac{4B_n}{D_n},\quad B_n\in\mathbb Z.
\]
The negative-evaluation note proves
\[
J_n:=D_n\widetilde E_n>
\frac{2^{n-7}}{2n+3}\longrightarrow\infty.
\tag{8.1}
\]
The global orthogonal note strengthens its exponential rate to
\[
\liminf_{n\to\infty}J_n^{1/n}\ge\frac{16}{\lambda}>1.
\tag{8.2}
\]

The integer
\[
K_n=1369\,\operatorname{lcm}(D_n,D_{2n})
\]
clears \(\mathcal S_n\). By (7.4),
\[
K_n(\zeta(3)-\mathcal S_n)>1369J_n.
\tag{8.3}
\]
At a good prime \(p\), \(p^3\mid D_p\), because
\(\widetilde q_p\mid D_p\) and \(v_p(\widetilde q_p)=3\).
Also \(\mathcal S_p\) is p-integral. It follows that \(K_p/p^3\)
is still an integer clearing factor for \(\mathcal S_p\), but
\[
\boxed{
\frac{K_p}{p^3}(\zeta(3)-\mathcal S_p)
>\frac{1369J_p}{p^3}\longrightarrow\infty.
}
\tag{8.4}
\]
Its lower exponential root rate along the good primes is still at
least \(16/\lambda>1\), since \(p^{3/p}\to1\).

Thus the new local cancellation is a genuine constructed arithmetic
gain, while a polynomial saving cannot change the exponential scale
of this primitive clearing scheme. Formula (8.4) is not a lower bound
for \(q_p^{\mathcal S}(\zeta(3)-\mathcal S_p)\): further reduction can
cancel common factors, and no global estimate for that cancellation
is proved here.

For reference, the explicit sufficient finite test
\[
390Bq_n^{\mathcal S}\lambda^{-2n}<1
\tag{8.5}
\]
would exclude every rational value with denominator at most \(B\).
Indeed, if \(\zeta(3)=a/b\) with \(1\le b\le B\), its positive
difference from a rational with denominator \(q_n^{\mathcal S}\)
is at least \(1/(Bq_n^{\mathcal S})\), contrary to (7.5).
This states the remaining height requirement; it does not supply
cofinally successful indices.

A strict exponential bound below \(\lambda^{2n}\) along a subsequence
would be sufficient. It is not asserted to be necessary at the
boundary: the polynomial factor in (7.5), and any sharper error
prefactor, matter when the denominator's exponential root rate is
exactly \(\lambda^2\).

## 9. Structural independence and the separate baseline

The new results use the actual cube moment equations, polynomial
orthogonality, a finite Euler transform, positive quadratic
minimization, and the proved local-ring block decomposition. No
irrationality measure or assumed cofinal residue success is used to
derive (4.2), (5.4), or (7.5)--(7.11).

The construction still belongs to the existing cube-polynomial
family: the zero-shift Euler formulation is exactly its reflected
readout. Presenting the Euler and reflected formulations as two
independent approximation families would double-count the same
mathematics.

The pinned repository also contains the separate package
[zeta3-original](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/zeta3-original/README.md).
Its README explicitly preserves the Liu--Zhang--Zhi
Apéry--Beukers formalization from
ahhwuhu/zeta_3_irrational at
e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1, together with the recovered
Zeta3Anchor.Certified wrapper. Its stated proof spine passes through
Legendre polynomials, an integer linear form, the positive Beukers
integral, a geometric estimate, and a prime-number-theorem denominator
bound. It has no AHVR premise.

That isolated package is an existing classical baseline. Importing
its irrationality endpoint would not prove the missing arithmetic
claim for \(\mathcal S_n\), the original \(r_n\), or the original
anchored \(T_n\). The README's prepared E08 work-check description
alone is also not a native pass receipt.

## 10. Exact source and evidence boundary

The inspected primary source files at the current pin are:

- OddZetaConditional/Zeta7EulerEnclosure.lean;
- OddZetaConditional/Zeta7EulerHankel.lean;
- OddZetaConditional/Zeta7EulerMomentConstruction.lean;
- OddZetaConditional/PositiveQuadraticMinimum.lean;
- OddZetaConditional/PositiveRankOneDeterminant.lean;
- OddZetaConditional/Zeta7EulerVariationalConstruction.lean;
- OddZetaConditional/Zeta7EulerAdjacent.lean;
- OddZetaConditional/Zeta7EulerStructuralClosure.lean;
- calibration/ZETA7_EULER_VARIATIONAL_CONSTRUCTION.md and .json;
- zeta3-original/README.md.

All paths above are relative to attack-on-zeta/ in the pinned
repository. The following evidence was read from the committed
[variational construction record](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA7_EULER_VARIATIONAL_CONSTRUCTION.json).
It is intermediate native work evidence, not final certification.

| Existing result | Exact accepted source | Recorded native binding | Scope |
| --- | --- | --- | --- |
| Generic positive quadratic minimum and rank-one determinant | 509d882f84d6620e7f90c2135f581aa83e8b8c0b | Request zeta7-ax02-edges-509d882f-e07-r1; E07; target +OddZetaConditional.PositiveQuadraticRankOneWorkCheck:leanArts; run 47671472232, job 146151409734; terminal exit 0 | Four printed reports use only propext, Classical.choice, Quot.sound |
| Constructed actual zeta(7) moment-to-variational adapter and adjacent structure | e69c4083e092def1318ac7479bf0061af504f8cb | Request zeta7-ax02-variational-e69c4083-e07-r1; E07; target +OddZetaConditional.Zeta7EulerVariationalWorkCheck:leanArts; run 47671936813, job 146152890729; terminal exit 0 | Five structural/explicit-argument reports use only standard axioms; a separate optional arithmetic wrapper prints one research axiom |
| New zeta(3) cross-identification, raw-trial bound, and exponential prime filter in this note | Current paper derivation | No native request or pass claimed | Paper proofs; no new Lean adapter or endpoint is being reported |

Read-only exact text comparison established that the two generic
matrix sources at the current pin equal their accepted-source files.
The current zeta(7) variational adapter likewise equals its accepted
source. No computed source hash or live worker state was used.

The generic exports actually available for reuse include
PositiveQuadraticMinimum.normalized_minimum_lower,
PositiveQuadraticMinimum.normalized_minimum_attained,
PositiveRankOneDeterminant.det_rankOne_shift, and
PositiveRankOneDeterminant.rankOne_slope_pos.

For zeta(7), the recorded actual adapter is
Zeta7EulerVariationalConstruction.ZETA7_EULER_HANKEL_VARIATIONAL.
Its actual moment input is
Zeta7EulerMomentConstruction.ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION.
The original Chebyshev route still has a separate polynomial-trial
bridge and denominator admission in its source contract. The
constructed adjacent route retains the ordinary hypothesis
AdjacentAdmission; its optional Research wrapper adds
AX04_ADJACENT_ROOT_DENOMINATOR_ADMISSION. A standard-axiom report
for a theorem with an explicit argument does not prove that argument.

The reusable matrix structure is therefore established. The new
zeta(3) statements here genuinely combine it with the original cube
family at paper level. The unresolved frontier remains the full
reduced arithmetic height, after the displayed exact cancellations.
