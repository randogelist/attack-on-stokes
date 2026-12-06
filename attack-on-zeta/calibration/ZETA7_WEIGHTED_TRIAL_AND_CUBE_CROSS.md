# Strengthening the actual zeta(7) Euler family from the existing zeta work

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Inspected source: 5b66e4542e9c6ff1ad0c04978f87272c9640ccec.

This packet strengthens the same rational Euler--Hankel roots already
defined in the project. Its new mathematical results are paper derivations.
The companion Lean modules prepare the coordinate-trial and seventh-power
LCM adapters, together with the exact pointwise quadratic-trial identities.
They have not been executed or checked on a native worker in this batch.
The repeated-polynomial integral estimate, lower contraction, and weighted
moment recurrence below are not claimed as new compiled declarations.

The central improvements are:

1. A rational quadratic trial improves diagonal exponential decay from
   the previous Chebyshev-envelope base \(34+24\sqrt2\) to \(10322/121\).
2. A lower contraction bound compares the adjacent rational gap with the
   actual error, within a factor of 17 on the relevant diagonal pairs.
3. The generic cube-moment source yields an integer five-term recurrence
   and a local congruence modulo \(p^4\) for the actual seventh-power moments.
4. The existing principal prime estimate supplies the seventh-power LCM
   budget directly; the required final primitive gcd saving remains open.

## 1. Keep the actual target and rational family fixed

Write \(z=\zeta(7)\), and retain

\[
L_J=\frac{64}{63}\sum_{j=0}^{J-1}2^{-j-1}
       \sum_{r=0}^{j}(-1)^r\binom jr(r+1)^{-7},
\qquad
\Phi_{J,m}(X)=\det[X-L_{J+i+j}]_{0\le i,j\le m},
\]

\[
\rho_{J,m}=-\frac{\Phi_{J,m}(0)}
                    {\Phi_{J,m}(1)-\Phi_{J,m}(0)},\qquad
\varepsilon_{J,m}=z-\rho_{J,m},\qquad
\Delta_{J,m}=\rho_{J+1,m}-\rho_{J,m}.
\]

The determinant has size \(m+1\), while the variational polynomial has
degree at most \(m\). The constructed [moment][moment-source] and
[variational][variational-source] providers give

\[
\varepsilon_{J,m}
=\min_{\substack{\deg Q\le m\\Q(1)=1}}
  \int_0^{1/2}y^JQ(y)^2\,d\nu(y)>0,
\qquad
d\nu(y)=\frac4{2835}
 \frac{[-\log(1-2y)]^6}{1-y}\,dy.
\tag{1}
\]

Its total mass is \(z\le64/63\). The existing support argument gives
\(\varepsilon_{J+1,m}\le\varepsilon_{J,m}/2\) and
\(\varepsilon_{J+1,m}\le\Delta_{J,m}\).

Every trial below is inserted into (1). The actual root and its reduced
denominator are unchanged.

## 2. A rational quadratic block with a completely finite certificate

Define

\[
Q_2(y)=\frac{12544y^2-8736y+1353}{5161},
\qquad
C(y)=y(12544y^2-8736y+1353),
\qquad
\mathcal B=\frac{10322}{121}.
\tag{2}
\]

The normalization is exact: \(Q_2(1)=1\). Two integer polynomial identities
certify its uniform weighted bound:

\[
\boxed{121-2C(y)=(1-2y)(112y-11)^2,}
\tag{3}
\]

\[
\boxed{14(121+2C(y))
=13+(28y+1)(112y-41)^2.}
\tag{4}
\]

On \(0\le y\le1/2\), their right sides are nonnegative. Hence

\[
|C(y)|\le121/2,\qquad
\boxed{|yQ_2(y)|\le\frac{121}{10322}=\mathcal B^{-1}.}
\tag{5}
\]

This proof requires only interval inequalities and polynomial algebra.
In particular, it does not require the project's still-separate general
Chebyshev trial adapter.

For the odd-degree remainder use

\[
R_1(y)=\frac{8y-3}{5},\qquad R_1(1)=1.
\]

The identity

\[
1-2y(8y-3)^2=(1-2y)(1-8y)^2
\]

gives \(yR_1(y)^2\le1/50\) on the same interval.

### Diagonal error theorem

Let \(n=2k+e\), where \(e\in\{0,1\}\). The normalized degree-\(n\) trial
\(Q=Q_2^kR_1^e\) satisfies

\[
y^nQ(y)^2=(y^2Q_2(y)^2)^k(yR_1(y)^2)^e
\le\mathcal B^{-2k}50^{-e}.
\]

Substitution into (1) proves

\[
\boxed{
0<\varepsilon_{n,n}
\le\frac{64}{63}\mathcal B^{-2k}50^{-e}
\le\frac{64}{63}\frac{\mathcal B}{50}\mathcal B^{-n}.
}
\tag{6}
\]

The final inequality also holds at even \(n\), since \(\mathcal B>50\).
Its exponential rate is

\[
\kappa_{\rm quad}=\log(10322/121)
=4.446242273111931\ldots.
\tag{7}
\]

The former diagonal Chebyshev envelope has exponential base
\(\mathcal B_{\rm old}=34+24\sqrt2=67.9411254969\ldots\), and exponent
\(4.218641528638117\ldots\). Thus (6) improves that sufficient envelope
by an exponential factor. It does not assert an exact error asymptotic
or optimality among all polynomial trials.

### A slightly stronger algebraic block

For a paper-only refinement, put \(r=\sqrt3/2\), \(c=2+\sqrt3\), and
\(T_3(u)=4u^3-3u\). Then

\[
H(y)=\frac{T_3(cy-r)}{44+24\sqrt3}
\]

satisfies \(H(0)=0\), \(H(1)=1\), and
\(|H(y)|\le(44+24\sqrt3)^{-1}\) on \(0\le y\le1/2\).
Indeed, \(cy-r\in[-r,1]\subset[-1,1]\), and

\[
1-T_3(u)^2=(1-u^2)(4u^2-1)^2\ge0.
\]

Therefore \(H(y)/y\) is a normalized quadratic polynomial and gives the
same argument with base \(44+24\sqrt3=85.5692193817\ldots\).
Its exponent is \(4.4493256318\ldots\).
The rational block (2) is retained for the exact integer certificates below.

## 3. Exact adjacent and direct-error tests

Let \(N=2k+1\ge1\) be odd, and set
\(q_N=\operatorname{den}(\rho_{N,N})\).
At the previous shift \(J=N-1\), use the degree-\(N\) trial

\[
Q(y)=Q_2(y)^k\,\frac{4y-1}{3}.
\]

It is normalized at one, and
\(|(4y-1)/3|\le1/3\) on the support. Hence

\[
\boxed{
0<\Delta_{N-1,N}\le\varepsilon_{N-1,N}
\le\frac{64}{567}
       \left(\frac{121}{10322}\right)^{N-1}.
}
\tag{8}
\]

For every positive integer \(B\), the entirely integer condition

\[
\boxed{
64Bq_N\,121^{N-1}<567\,10322^{N-1}
}
\tag{9}
\]

therefore implies the existing
\(\operatorname{AdjacentCheck}(B,N-1,N)\).
It excludes every rational value with reduced denominator at most \(B\),
by the project's [actual adjacent receiver][adjacent-source].

The direct error bound (6) gives the less restrictive sufficient
denominator-exclusion test

\[
\boxed{
64Bq_N\,121^{N-1}<3150\,10322^{N-1}.
}
\tag{10}
\]

This uses \(3150=63\cdot50\) and the existing generic
[positive rational approximation receiver][receiver-source].
It certifies \(Bq_N\varepsilon_{N,N}<1\); it does not assert (9).

Neither (9) nor (10) has been proved to hold for unbounded denominator
budgets. They are new explicit sufficient tests, not new global axioms.

## 4. A lower contraction from finite polynomial spectral algebra

The upper half-contraction only uses the support. The actual density gives
a quantitative lower contraction as well.

### Polynomial Rayleigh lemma

Let \(a\ge0\), and let \(P\ne0\) be a real polynomial of degree at most \(m\).
Put

\[
I_0=\int_0^1t^aP(t)^2\,dt,\qquad
r_P=\frac{\int_0^1t^{a+1}P(t)^2\,dt}{I_0}.
\]

Then

\[
\boxed{r_P\ge
\left(\frac{a+1}{2m+a+2}\right)^2.}
\tag{11}
\]

Here is a finite-dimensional proof. In the inner product with weight
\(t^a\,dt\), the polynomial operator

\[
\mathcal L_aP=-t^{-a}
 \frac d{dt}\left[t^{a+1}(1-t)P'(t)\right]
\]

is self-adjoint by integration by parts. It preserves polynomials of
degree at most \(m\); in the monomial basis its diagonal entries are
\(\ell(\ell+a+1)\), \(0\le\ell\le m\). The spectral theorem in this finite
positive inner product therefore gives, with \(A=a+1\) and
\(M=m(m+A)\),

\[
\int_0^1t^{a+1}(1-t)P'(t)^2\,dt\le M I_0.
\]

All boundary terms vanish, including at zero since \(a+1>0\).
Integrating the derivative of \(t^{a+1}(1-t)P(t)^2\), then applying
Cauchy--Schwarz and
\(\mathbb E[t^2]\ge\mathbb E[t]^2=r_P^2\), yields

\[
[A-(A+1)r_P]^2\le4M r_P(1-r_P).
\]

Solving this quadratic inequality gives

\[
r_P\ge
\frac{A^2}{A(A+1)+2M+2\sqrt{M(M+A)}}.
\tag{12}
\]

Since \(\sqrt{M(M+A)}\le M+A/2\), the denominator in (12) is at most
\((2m+A)^2+2A\le(2m+A+1)^2\). This proves (11), also when \(m=0\).

### Increasing tilt and the actual Euler measure

Use \(t=2y\) in (1). Up to a positive constant, its density at shift \(J\)
is

\[
t^{J+6}V(t)\,dt,\qquad
V(t)=\frac{[-\log(1-t)/t]^6}{1-t/2}.
\]

Both factors defining \(V\) are increasing on \((0,1)\). For the
probability law proportional to \(t^{J+6}P(t)^2\,dt\),

\[
\frac{\mathbb E[tV]}{\mathbb E[V]}\ge\mathbb E[t],
\]

because
\(\operatorname{Cov}(t,V)
=\tfrac12\mathbb E[(t-t')(V(t)-V(t'))]\ge0\).
All integrals are finite; the endpoint logarithmic singularity is
integrable.

Apply (11) with \(a=J+6\), remembering the factor \(y=t/2\).
For every admissible polynomial the shift-\(J+1\) energy is at least

\[
a_{J,m}=\frac12\left(\frac{J+7}{2m+J+8}\right)^2
\]

times its shift-\(J\) energy. Taking the two minima proves

\[
\boxed{
\frac12\left(\frac{J+7}{2m+J+8}\right)^2\varepsilon_{J,m}
\le\varepsilon_{J+1,m}
\le\frac12\varepsilon_{J,m}.
}
\tag{13}
\]

This uses no prime estimate, GRH, or Chebyshev trial hypothesis.
The same proof for the Euler weight associated with any real \(s>1\)
replaces \(J+7\) by \(J+s\) and \(2m+J+8\) by \(2m+J+s+1\).
In particular it also strengthens the corresponding weights three and five.

## 5. What lower contraction adds to the arithmetic route

Define the positive rational constant

\[
C_{J,m}=2\left(\frac{2m+J+8}{J+7}\right)^2-1.
\]

Since
\(\Delta_{J,m}=\varepsilon_{J,m}-\varepsilon_{J+1,m}\),
equation (13) gives

\[
\boxed{
\varepsilon_{J+1,m}\le\Delta_{J,m}
\le C_{J,m}\varepsilon_{J+1,m}.
}
\tag{14}
\]

Both \(J=m=n\) and \(J=N-1,m=N\) have \(C_{J,m}\le17\). In the second,
which matches the diagonal phase and denominator above,

\[
\boxed{
\varepsilon_{N,N}\le\Delta_{N-1,N}
\le17\varepsilon_{N,N}.
}
\tag{15}
\]

For any specified unbounded set of positive indices \(S\), (15) implies
the exact equivalence

\[
\inf_{N\in S}q_N\Delta_{N-1,N}=0
\quad\Longleftrightarrow\quad
\inf_{N\in S}q_N\varepsilon_{N,N}=0.
\tag{16}
\]

The budget quantifiers are likewise equivalent after multiplying a
requested budget by 17. This compares two arithmetic admissions for the
same family. Neither side has been shown necessary for irrationality.

Two further consequences follow from the explicit constant:

* If \(J\to\infty\) and \(m=o(J)\), then
  \(\varepsilon_{J+1,m}/\varepsilon_{J,m}\to1/2\), and
  \(\Delta_{J,m}/\varepsilon_{J+1,m}\to1\).
  Thus adjacent-gap sharpness extends to the whole sublinear-degree range.
* Along every sequence with \(J+m\to\infty\), for the same positive
  denominator factor \(q=\operatorname{den}(\rho_{J+1,m})\),
  \(0\le\log(q\Delta_{J,m})-\log(q\varepsilon_{J+1,m})
  \le\log C_{J,m}=o(J+m)\).
  The two products have the same exponential rates even outside a
  fixed degree-to-shift cone.

### A two-root carry margin

Suppose one existing adjacent certificate is supplied:
\(Bq\Delta_{J,m}<1\), where \(q=\operatorname{den}(\rho_{J+1,m})\).
Equation (14) gives the rational enclosure

\[
\rho_{J+1,m}+\frac{\Delta_{J,m}}{C_{J,m}}
\le z\le\rho_{J+1,m}+\Delta_{J,m}.
\]

Consequently every reduced rational \(a/b\) with \(1\le b\le B\) is at
distance at least

\[
\boxed{
\eta=\min\left\{
  \frac{\Delta_{J,m}}{C_{J,m}},
  \frac1{Bq}-\Delta_{J,m}
\right\}>0
}
\tag{17}
\]

from \(z\). If \(a/b\le\rho_{J+1,m}\), use the first term; otherwise
rational separation gives \(a/b-\rho_{J+1,m}\ge1/(Bq)\), and the second
term applies.

The existing [adjacent-to-carry transport][carry-transport] can therefore
use (17) instead of its third-root lower margin. For its starting index
\(n_0\ge3\), take \(B=n_0!\) and

\[
K=\max\{n_0+1,\lceil3/(4\eta)\rceil\}.
\]

Then \(4K!\eta\ge3\), and the same proof finds a nonzero original Euler
carry in \(n_0\le k<K\). The carry sequence itself remains
\(t_k=\lfloor k!L_{k^2}+1/2\rfloor\) and
\(c_k=t_{k+1}-(k+1)t_k\).
One supplied adjacent certificate gives this finite consequence;
cofinal supply remains open.

## 6. The exact cube-to-seventh weighted moment adapter

The existing [reciprocal moment functional][reciprocal-source] and
[Euler operator ladder][euler-ladder-source] already work for every
natural exponent despite their zeta(3) filenames. Define

\[
\nu_s(P)=\sum_{i\ge0}\frac{P_i}{(i+1)^s},\qquad
\nu_{s,J}(P)=\nu_s((1-x)^JP),\qquad
E=x\frac d{dx}+1.
\]

The source proves \(\nu_{s+1}(EP)=\nu_s(P)\) and its iterates.
The new weighted adapter is

\[
B_J=x(1-x)\frac d{dx}+1-(J+2)x.
\]

Its polynomial identity

\[
E((1-x)^{J+1}P)=(1-x)^JB_JP
\]

gives

\[
\boxed{\nu_{s+1,J}(B_JP)=\nu_{s,J+1}(P).}
\tag{18}
\]

With the rightmost operator acting first, four applications give

\[
\boxed{
\nu_{7,J}(B_JB_{J+1}B_{J+2}B_{J+3}P)
=\nu_{3,J+4}(P).
}
\tag{19}
\]

Equivalently, if \(T_J=B_JB_{J+1}B_{J+2}B_{J+3}\), then
\((1-x)^JT_JP=E^4((1-x)^{J+4}P)\).
For \(s\ge1\), \(\nu_{s,J}\) is integration against
\((1-x)^J(-\log x)^{s-1}dx/(s-1)!\).
Thus \(\nu_{7,J}\) is the same functional defining the ordinary
orthogonal polynomial representation of the actual Euler root.

### Integer recurrence

Write

\[
M_{s,J}(i)=\sum_{h=0}^{J}
 \frac{(-1)^h\binom Jh}{(i+h+1)^s}.
\]

Since \(B_Jx^i=(i+1)x^i-(i+J+2)x^{i+1}\), (18) reads

\[
\boxed{
M_{s,J+1}(i)
=(i+1)M_{s+1,J}(i)
 -(i+J+2)M_{s+1,J}(i+1).
}
\tag{20}
\]

Writing \(T_Jx^i=\sum_{r=0}^4c_r(i,J)x^{i+r}\), equation (19) gives

\[
\boxed{
\sum_{r=0}^4c_r(i,J)M_{7,J}(i+r)=M_{3,J+4}(i).
}
\tag{21}
\]

All \(c_r(i,J)\) are integers; the endpoint coefficients are
\[
c_0(i,J)=(i+1)^4,\qquad c_4(i,J)=(i+J+5)^4.
\]

The latter follows because the coefficient of each successive
degree-raising choice, with the operators in the stated order, is
\(-(i+J+5)\).

### A local congruence modulo the fourth power of a prime

Let \(p\) be prime and \(i+J+5<p^2\). Every integer denominator base
occurring in these moments has \(p\)-valuation at most one. Its seventh
power therefore has valuation at most seven, and its cube at most three.
Hence

\[
F_h=p^7M_{7,J}(h)\in\mathbb Z_{(p)}
\quad(i\le h\le i+4),\qquad
G_i=p^3M_{3,J+4}(i)\in\mathbb Z_{(p)},
\]

and

\[
\boxed{
\sum_{r=0}^4c_r(i,J)F_{i+r}=p^4G_i
\equiv0\pmod{p^4}.
}
\tag{22}
\]

Here congruence is in the local ring \(\mathbb Z_{(p)}\).
If \(p\nmid i+J+5\), the leading coefficient is a unit, so four preceding
entries determine the next scaled seventh-power moment modulo \(p^4\).
Singular indices where that unit condition fails must be retained.

This is a concrete arithmetic constraint on the actual moment table.
It does not say that the Hankel matrix has rank four: the coefficients
depend on the sum of its row and column indices.

### Why this does not transport a cubic annihilator automatically

For a row shift \(j\), the exact operator is

\[
B_{J,j}=B_J+j(1-x)I,\qquad
B_J(x^jP)=x^jB_{J,j}P.
\]

Thus (19) with \(x^jP\) becomes

\[
\nu_{7,J}\!\left(
x^jB_{J,j}B_{J+1,j}B_{J+2,j}B_{J+3,j}P\right)
=\nu_{3,J+4}(x^jP).
\tag{23}
\]

The transformed polynomial depends on \(j\). Equations (19)--(23)
therefore supply exact cross-weight identities and local arithmetic
relations, without identifying a cube orthogonal polynomial with the
seventh-power polynomial or transferring its irrationality theorem.

## 7. A small source adapter and fixed-data analytic ordering

Choosing the last coordinate in the already constructed minimum gives
the normalized monomial \(Q(y)=y^m\). Its Gram energy is exactly
the Euler error \(E_{J+2m}=z-L_{J+2m}\). Therefore

\[
\boxed{
0<\varepsilon_{J,m}\le E_{J+2m}
\le\frac{64}{63\,2^{J+2m}},\qquad
\rho_{J,m}\ge L_{J+2m}.
}
\tag{24}
\]

The companion module prepares this statement and its explicit integer
budget receiver
\(64B\,\operatorname{den}(\rho_{J,m})<63\,2^{J+2m}\).
The remaining arithmetic premise is an ordinary theorem argument.

More generally, multiply an attained normalized minimizer at shift
\(J+2k\), degree \(m\), by \(y^k\). Then

\[
\boxed{
\varepsilon_{J,m+k}\le\varepsilon_{J+2k,m},
\qquad
\rho_{J,m+k}\ge\rho_{J+2k,m}.
}
\tag{25}
\]

Both sides use Euler data through the same maximal index
\(J+2m+2k\). This gives an analytic ordering under a fixed data budget.
Reduced denominators are not ordered by (25).

## 8. Reuse the principal arithmetic input at power seven

The current native zeta(3) [LCM source][lcm-source] already contains proof
bodies for

\[
\log D_N=\psi(N),\qquad D_N=\operatorname{lcm}(1,\ldots,N),
\]

and, for every natural \(k\),
\[
\psi(N)\le cN,\quad kc\le\log A,\quad A>0
\quad\Longrightarrow\quad D_N^k\le A^N.
\tag{26}
\]

There is no need to build another prime-to-LCM bridge for \(k=7\).
The [principal square-root bound][ahvr-envelope-source]
\[
|\psi(x)-x|\le C(L+\log x)^2\sqrt x
\]
gives the exact finite consequence
\[
\boxed{
|\log D_N^7-7N|
\le7C(L+\log N)^2\sqrt N\quad(N>1).
}
\tag{27}
\]

The companion source prepares the \(k=7\) specialization and the exact
logarithmic-error identity from which (27) follows.

The selected input named AHVRPNT in the current
[native soft-A source][softa-source] is the principal-character
RawCharacterEstimate at modulus one. The sharp critical-line
zero-statistic hypothesis, a proposed implication to Dirichlet GRH, and
uniform all-character estimates are separate interfaces.
In particular, the native principalIndicator is an indicator of modulus
one, suitable for its primitive-character convention. An extension to
all characters must use the correct principal main term and bad Euler
factors. None of the new error bounds (6), (8), (13), or (24) needs that
extension.

## 9. The improved primitive gcd target, with exact normalization

Let \(P_N\in\mathbb Z[x]\) be the primitive degree-\(N\) polynomial
orthogonal for
\[
(1-x)^N(-\log x)^6\,dx/720,
\]
with sign chosen so \(P_N(-1)>0\). The positive definite rational moment
system gives such a polynomial; its roots are in \((0,1)\), so the
normalization at \(-1\) is nonzero.
The Euler minimum (1), with \(x=1-2y\), has normalized minimizer
\(P_N(x)/P_N(-1)\).

The polynomial
\[
A_N(x)=\frac{(1-x)^NP_N(x)-2^NP_N(-1)}{1+x}
\]
has integer coefficients and degree at most \(2N-1\).
Orthogonality gives
\[
\int\frac{P_N(x)^2}{1+x}\,d\mu_N
=P_N(-1)\int\frac{P_N(x)}{1+x}\,d\mu_N,
\]
because \((P_N(x)-P_N(-1))/(1+x)\) has degree at most \(N-1\).
Substituting the polynomial division identity into the error integral
therefore gives
\[
\rho_{N,N}
=-\frac{64}{63\,2^NP_N(-1)}
 \sum_{r=0}^{2N-1}\frac{[x^r]A_N}{(r+1)^7}.
\tag{28}
\]

Put \(D=D_{2N}\),
\[
b_N=D^7\sum_r\frac{[x^r]A_N}{(r+1)^7}\in\mathbb Z,\qquad
g_N=\gcd(64b_N,\;63\,2^ND^7P_N(-1)).
\]
With gcd taken positive, the actual reduced denominator is exactly
\[
\boxed{
q_N=\frac{63\,2^ND_{2N}^7P_N(-1)}{g_N}.
}
\tag{29}
\]

This is the final root gcd after primitive polynomial normalization.
It is distinct from the common content of unnormalized cofactor minors.

Combining (8) and (29), for odd \(N\),
\[
\boxed{
q_N\Delta_{N-1,N}
\le\frac{64\mathcal B}{9}
\frac{D_{2N}^7P_N(-1)}{g_N}
\left(\frac2{\mathcal B}\right)^N.
}
\tag{30}
\]

By (27), \(\log D_{2N}^7=14N+o(N)\).
Consequently the following concrete cofinal arithmetic statement would
suffice: for some fixed \(c>0\), along an unbounded sequence of odd \(N\),
\[
\boxed{
\log g_N-\log P_N(-1)
\ge\left[14-\log(\mathcal B/2)+c\right]N.
}
\tag{31}
\]

It would make the right side of (30) tend to zero exponentially and thus
supply every adjacent denominator budget.
The threshold is
\[
14-\log(\mathcal B/2)=10.246904907448014\ldots,
\]
improving the old envelope's threshold
\(14-\log(17+12\sqrt2)=10.474505651921827\ldots\).

Statement (31) is OPEN. Equations (21)--(22) are new local information
to investigate against it; neither prime distribution nor cofactor
content alone establishes this final gcd margin.

## 10. Transfer to the existing finite-phase route

Keep the same exact diagonal phase
\[
\alpha_p=p!\rho_{p^2,p^2}.
\]
Under the temporary assumption \(z\in\mathbb Q\), \(p!z\) is an integer
for every sufficiently large prime \(p\). Equation (6) then gives
\[
|\alpha_p-p!z|
\le\exp\!\left[-\kappa_{\rm quad}p^2+O(p\log p)\right].
\tag{32}
\]

Thus any fixed cutoff
\[
X_p=\lfloor e^{\tau p^2}\rfloor,\qquad
0<\tau<\kappa_{\rm quad},
\]
satisfies \(X_p|\alpha_p-p!z|\to0\).
The previous \(\tau=4\) remains valid. The explicit larger choice
\(\tau=22/5\) is now valid as well, since \(4.4<4.4462422731\ldots\);
the former Chebyshev envelope alone did not justify that choice.

This improves the approximation input to a finite-phase contradiction.
A mean estimate and an estimate for the actual selected phase are still
different obligations. No assertion here supplies the selected-phase
dominance, the final gcd margin, or cofinal adjacent certificates.
Changing \(\tau\) also changes the finite statistic that a selector must
control, so a selector at one cutoff is not silently transferred to another.

## 11. Concrete next mathematical step

The arithmetic calculation can now use a precise interface:

1. Apply (22) to the scaled actual Euler moments, keeping the exceptional
   indices where \(p\mid i+J+5\).
2. Determine how those local relations affect the primitive polynomial
   \(P_N\) and the readout numerator \(b_N\) in (28).
3. Prove a saving for the final ratio \(g_N/P_N(-1)\) strong enough for
   (31), or prove an actual selected-phase certificate for (32).

This is a route toward the remaining arithmetic estimate. A rank claim
for the entire Hankel matrix, a replacement family, or an average over
independently chosen phases would not supply that estimate.

## 12. Deliverables and evidence boundary

New opt-in prepared source:

* [Zeta7EulerCrossInference.lean](../OddZetaConditional/Zeta7EulerCrossInference.lean):
  coordinate trial, coordinate envelope and conditional receiver,
  exact pointwise quadratic-trial core, and seventh-power LCM adapter.
* [Zeta7EulerCrossInferenceWorkCheck.lean](../OddZetaConditional/Zeta7EulerCrossInferenceWorkCheck.lean):
  declarations to inspect in a future explicitly assigned native check.

The prospective target is
OddZetaConditional.Zeta7EulerCrossInferenceWorkCheck in the attack-on-zeta
package. No execution request is submitted by this paper/source batch.
The existing toolchain and dependency pins are preserved.

Review performed here: independent mathematical checks of the trial,
Rayleigh argument, local moment recurrence, exact integer constants, and
primitive readout; exact symbolic expansion of the five polynomial
identities; static source inspection. This is not a Lean work pass.

The following remain separate:

| Claim | Status in this batch |
|---|---|
| Improved trial, lower contraction, moment recurrence | Paper derived |
| Small Lean adapters and pointwise trial identities | Prepared source, unexecuted |
| Full repeated-polynomial trial and lower-contraction formalization | Not supplied |
| Final gcd margin, cofinal adjacent supply, actual selected-phase estimate | Open |
| Native work pass for these new files | None recorded |
| Final certification, database admission, binary publication | Not claimed |

No project goal, provider pin, existing research assumption, or historical
evidence record is changed by this addition.

## Pinned source references

[moment-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta7EulerMomentConstruction.lean
[variational-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta7EulerVariationalConstruction.lean
[adjacent-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta7EulerStructuralClosure.lean
[receiver-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/PositiveRationalApproximation.lean
[carry-transport]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta-odd/Zeta7Spine/ADJACENT_CERTIFICATE_TO_RESIDUE_LIMSUP.md
[reciprocal-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta3ReciprocalMomentEdge.lean
[euler-ladder-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta3EulerMomentBridge.lean
[lcm-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta3Native/LCMArithmetic.lean
[ahvr-envelope-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta3Native/AHVREnvelope.lean
[softa-source]: https://github.com/randogelist/attack-on-stokes/blob/5b66e4542e9c6ff1ad0c04978f87272c9640ccec/attack-on-zeta/OddZetaConditional/Zeta3Native/SoftA.lean
