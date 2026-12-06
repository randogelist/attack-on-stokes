# Zeta(3): a paired moment arithmetic route

## Status and scope

This is a B-Tier paper derivation, not a Lean theorem, native work-check
result, or final certification. It changes the polynomial family and
the readout. It does not prove the open cofinal certificate for the
original reciprocal-cube determinant roots.

The finite paired readout below has an explicit integer denominator
theorem. A shifted Jacobi specialization also has a positive integral
and a global decay bound. Together with the prime number theorem as an
external arithmetic input, these give a complete small-linear-form
argument on paper.

The mechanism is the classical square-Mellin/Beukers mechanism.
At zero shift it recovers the Apéry coefficients exactly. The growing
shift used here gives a different sequence, but no claim of historical
novelty or structural independence from Beukers is made.

The actual Euler/resolvent interfaces and any separate native work
checks for them do not by themselves admit the analytic or arithmetic
bridges proved on paper here.

## 1. The actual Euler ladder and a paired extension

For a polynomial f(t)=sum a_i*t^i, define

\[
L_s(f)=\sum_i\frac{a_i}{(i+1)^s},\qquad
\mathcal E f=t f'(t)+f(t).
\]

For every integer s>=1, coefficientwise calculation gives

\[
L_s(\mathcal E f)=L_{s-1}(f),\qquad L_0(f)=f(1).
\]

In particular,

\[
\boxed{L_3(\mathcal E^3 f)=f(1).}
\tag{1.1}
\]

This identity uses the actual reciprocal-cube moments. On |z|<1, the
corresponding resolvents

\[
F_s(z)=\sum_{k\ge0}\frac{z^k}{(k+1)^s}
\]

satisfy (z*d/dz+1)F_s=F_(s-1), with F_0(z)=1/(1-z).
Also F_3(z)=Li_3(z)/z, with its removable value at zero. The finite
identity (1.1) is not an assertion that three derivatives can be
evaluated at the singular endpoint z=1.

There is an exact product-coordinate extension of L_3:

\[
\boxed{
L_3(f)
=\frac12\int_0^1\int_0^1 f(xy)(-\log(xy))\,dx\,dy.
}
\tag{1.2}
\]

It suffices to check a monomial: the two terms -log x and -log y
each contribute half of (i+1)^(-3).

For real polynomials P and Q, define the paired resolvent form

\[
\mathcal B(P,Q)
=\frac12\int_0^1\int_0^1
P(x)Q(y)\frac{-\log(xy)}{1-xy}\,dx\,dy.
\tag{1.3}
\]

This integral is absolutely convergent. Polynomials are bounded on
[0,1], and the integral of the positive kernel in (1.3) is zeta(3).

The choice P(x)Q(y) is a new readout, not the old single-variable
moment expression evaluated at P(t)Q(t).

## 2. A complete finite and limiting readout

Put H_N^(s)=sum_(k=1)^N k^(-s), with H_0^(s)=0. For N>=1 let

\[
K_{ij}^{(N)}
=\frac12\sum_{k=1}^N
\left[
\frac1{(k+i)^2(k+j)}
+\frac1{(k+i)(k+j)^2}
\right].
\]

Every quantity here is rational. The diagonal is

\[
\boxed{K_{ii}^{(N)}=H_{N+i}^{(3)}-H_i^{(3)}.}
\tag{2.1}
\]

For i!=j, use the elementary identity

\[
\frac12\left[\frac1{u^2v}+\frac1{uv^2}\right]
=\frac{u^{-2}-v^{-2}}{2(v-u)}.
\]

It gives

\[
\boxed{
K_{ij}^{(N)}
=
\frac{
H_j^{(2)}-H_i^{(2)}
-\bigl(H_{N+j}^{(2)}-H_{N+i}^{(2)}\bigr)
}{2(j-i)}.
}
\tag{2.2}
\]

If P=sum_(i=0)^d a_i*t^i and Q=sum_(j=0)^d b_j*t^j, padding with
zeros when necessary, then

\[
\mathcal B_N(P,Q)=\sum_{i,j=0}^d a_i b_j K_{ij}^{(N)}
\]

is also the integral in (1.3) with 1/(1-xy) replaced by
sum_(k=0)^(N-1)(xy)^k.

A quantitative limiting justification is available directly. Define

\[
M_P(s)=\int_0^1x^{s-1}P(x)\,dx
=\sum_i\frac{a_i}{s+i},\qquad \Re s>0.
\]

Then

\[
\mathcal B_N(P,Q)
=-\frac12\sum_{k=1}^N
\bigl(M_P(s)M_Q(s)\bigr)'_{s=k}.
\tag{2.3}
\]

For real k>=1, with |a|_1=sum|a_i|,

\[
|M_P(k)|\le |a|_1/k,\qquad
|M_P'(k)|\le |a|_1/k^2.
\]

Consequently the series is absolutely convergent and

\[
\boxed{
|\mathcal B(P,Q)-\mathcal B_N(P,Q)|
\le\frac{|a|_1|b|_1}{2N^2}.
}
\tag{2.4}
\]

All passages here fix P and Q first; no uniformity in their degrees is
silently assumed.

Taking N to infinity in (2.1)-(2.2) yields

\[
\boxed{
K_{ii}=\zeta(3)-H_i^{(3)},\qquad
K_{ij}=\frac{H_j^{(2)}-H_i^{(2)}}{2(j-i)}\quad(i\ne j).
}
\tag{2.5}
\]

Thus the coefficient of zeta(3) in the paired matrix is the identity
matrix. All its off-diagonal entries are rational. This differs from
the rank-one zeta coefficient in the original moment pencil.

## 3. Exact denominator clearing

Define

\[
A(P,Q)=\sum_i a_i b_i
\]

and the explicit rational number

\[
R(P,Q)=
\sum_i a_i b_i H_i^{(3)}
-\frac12\sum_{i<j}(a_i b_j+a_j b_i)
 \frac{H_j^{(2)}-H_i^{(2)}}{j-i}.
\tag{3.1}
\]

Equation (2.5) gives the exact identity

\[
\boxed{\mathcal B(P,Q)=A(P,Q)\zeta(3)-R(P,Q).}
\tag{3.2}
\]

Let ell_d=lcm(1,...,d), with ell_0=1. If P,Q have integer coefficients,
then

\[
\boxed{A(P,Q)\in\mathbb Z,\qquad
2\ell_d^3R(P,Q)\in\mathbb Z.}
\tag{3.3}
\]

Indeed, ell_d^3*H_i^(3) is integral. For i<j<=d,

\[
\ell_d^3
\frac{H_j^{(2)}-H_i^{(2)}}{j-i}
=
\frac{\ell_d}{j-i}
\sum_{k=i+1}^j\left(\frac{\ell_d}{k}\right)^2
\]

is integral. This proves (3.3) term by term.

For a square pair P=Q, the factor 2 cancels:

\[
A(P)=\sum_i a_i^2,
\]
\[
R(P)=\sum_i a_i^2H_i^{(3)}
-\sum_{i<j}a_i a_j
\frac{H_j^{(2)}-H_i^{(2)}}{j-i},
\]
\[
\boxed{
\mathcal B(P,P)=A(P)\zeta(3)-R(P),\quad
A(P)\in\mathbb Z,\quad \ell_d^3R(P)\in\mathbb Z.
}
\tag{3.4}
\]

For nonzero P, A(P)>0. No reduced-denominator conjecture or primitive
cofactor gcd is used in this theorem.

An equivalent partial-fraction explanation is useful. If M=M_P, then

\[
M(s)^2=\sum_i\frac{a_i^2}{(s+i)^2}
+\sum_i\frac{\beta_i}{s+i},
\qquad
\beta_i=2a_i\sum_{j\ne i}\frac{a_j}{j-i}.
\]

The pairwise antisymmetry gives sum(beta_i)=0. Differentiating and
summing therefore removes the zeta(2) coefficient exactly, leaving
(3.4). This cancellation is finite algebra.

### The positivity boundary

The paired form is not positive definite on all real polynomials.
For example,

\[
\mathcal B(2-5t,2-5t)=29\zeta(3)-35<0,
\]

where the strict sign follows from the elementary integral-test bound

\[
\zeta(3)<H_5^{(3)}+\frac1{50}
=\frac{260423}{216000}<\frac{35}{29}.
\]

Meanwhile B(1,1)=zeta(3)>0. Thus the original positive moment-matrix
theorems cannot be reused as a positivity proof for this paired form.
A chosen family needs its own nonvanishing or positivity argument.

## 4. An explicit shifted Jacobi family

For integers m,n>=0 define

\[
Q_{m,n}(x)=\frac1{n!}
\frac{d^n}{dx^n}\left[x^{m+n}(x-1)^n\right].
\tag{4.1}
\]

Direct expansion gives

\[
\boxed{
Q_{m,n}(x)=
\sum_{i=0}^n(-1)^{n-i}
\binom ni\binom{m+n+i}{n}x^{m+i}.
}
\tag{4.2}
\]

Hence Q_(m,n) is an integer polynomial of degree m+n. It has a zero
of order m at zero and Q_(m,n)(1)=1.

Repeated integration by parts gives, for Re(s)>0,

\[
\boxed{
M_{m,n}(s):=\int_0^1x^{s-1}Q_{m,n}(x)\,dx
=\frac{\prod_{j=1}^n(s-j)}
       {\prod_{i=0}^n(s+m+i)}.
}
\tag{4.3}
\]

All boundary terms vanish: at 1 the seed has a zero of order n; at
0 the products in each boundary term have real exponent Re(s)+m>0.
The final beta integral has exponent s+m-1 and is convergent.

In particular Q_(m,n) is orthogonal for ordinary Lebesgue measure to
1,x,...,x^(n-1). Its degree is m+n, so m>0 provides extra degrees
beyond these n constraints.

Write

\[
B_{m,n}=\mathcal B(Q_{m,n},Q_{m,n}).
\]

The finite arithmetic theorem already gives

\[
B_{m,n}=A_{m,n}\zeta(3)-R_{m,n},\qquad
A_{m,n}\in\mathbb Z_{>0},\quad
\ell_{m+n}^3R_{m,n}\in\mathbb Z.
\tag{4.4}
\]

The next section proves positivity and a useful exact integral for
every m,n, without assuming any irrationality statement.

## 5. The positive triple integral: full Barnes derivation

The analytic tools in this section are the residue theorem, Euler's
beta/reflection identities, Fubini under absolute convergence, and
ordinary Fourier inversion in logarithmic coordinates. They are
standard analytic inputs; no irrationality theorem is an input.

We prove

\[
\boxed{
2B_{m,n}=
\int_{[0,1]^3}
\frac{
x^{m+n}(1-x)^n\,y^{m+n}(1-y)^n\,z^n(1-z)^n
}{
[1-(1-xy)z]^{n+1}
}
\,dx\,dy\,dz.
}
\tag{5.1}
\]

The right side is strictly positive.

### 5.1 Contour sign and the factor 2

Fix 0<c<1 and let M(s)=M_(m,n)(s). By (2.3),

\[
2B_{m,n}=-\sum_{k=1}^{\infty}(M(s)^2)'_{s=k}.
\]

The function (pi/sin(pi*s))^2 has principal part (s-k)^(-2) at an
integer k, with no simple-pole term. Thus

\[
\operatorname{Res}_{s=k}
\left(M(s)^2\left(\frac\pi{\sin\pi s}\right)^2\right)
=(M^2)'(k).
\]

Close the upward vertical line Re(s)=c to the right, using a right
edge at a positive half-integer. The contour is clockwise. Therefore

\[
\boxed{
2B_{m,n}
=\frac1{2\pi i}
\int_{c-i\infty}^{c+i\infty}
M(s)^2\left(\frac\pi{\sin\pi s}\right)^2\,ds.
}
\tag{5.2}
\]

For completeness, first send the horizontal edges to imaginary
infinity with the right edge fixed. Their integrals vanish by the
exponential decay of the sine factor. Then send the half-integer
right edge to infinity. Since M(s)=O(1/s), its integral is O(R^(-2))
there, dominated by a constant times 1/cosh(pi*Im(s))^2.
The residue series is absolutely convergent by (2.4).

The zeros at 1,...,n cause no exception: the corresponding derivative
residues are zero.

### 5.2 Reflection and two beta factors

The rational identity (4.3) can be written

\[
M(s)=\frac{\Gamma(s)\Gamma(s+m)}
           {\Gamma(s-n)\Gamma(s+m+n+1)}.
\]

Euler reflection gives

\[
M(s)^2\left(\frac\pi{\sin\pi s}\right)^2
=
\Gamma(s)^2\Gamma(n+1-s)^2
\frac{\Gamma(s+m)^2}{\Gamma(s+m+n+1)^2}.
\tag{5.3}
\]

There is no surviving sign: the factor (-1)^n is squared.

For Re(s)=c>0,

\[
\frac{\Gamma(s+m)}{\Gamma(s+m+n+1)}
=\frac1{n!}\int_0^1x^{s+m-1}(1-x)^n\,dx.
\]

Insert two such beta integrals in (5.2). This yields

\[
\frac1{(n!)^2}
\int_0^1\int_0^1
x^{m-1}(1-x)^n y^{m-1}(1-y)^n
\left[
\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
\Gamma(s)^2\Gamma(n+1-s)^2(xy)^s\,ds
\right]dx\,dy.
\tag{5.4}
\]

This exchange is absolute, also when m=0. The x,y integrals then
have exponents c+m-1>-1. On the vertical line,

\[
\Gamma(s)\Gamma(n+1-s)
=\frac{\pi\prod_{j=1}^n(j-s)}{\sin\pi s},
\]

so its squared absolute value has exponential decay times a fixed
polynomial in |Im(s)|.

### 5.3 An explicit Mellin convolution

For v>0 define

\[
h_n(v)=\int_0^\infty
\frac{t^n}{(1+t)^{n+1}(t+v)^{n+1}}\,dt.
\]

For 0<Re(s)<n+1, Fubini and two beta integrations give

\[
\begin{aligned}
\int_0^\infty v^{s-1}h_n(v)\,dv
&=
\left[\int_0^\infty\frac{u^{s-1}}{(1+u)^{n+1}}\,du\right]^2\\
&=\frac{\Gamma(s)^2\Gamma(n+1-s)^2}{(n!)^2}.
\end{aligned}
\tag{5.5}
\]

For the first equality, set v=t*u in the inner integral. The remaining
t integral is the same beta integral. For real s in the strip this
also follows directly by Tonelli; absolute convergence gives the
complex version.

Mellin inversion now gives

\[
\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
\Gamma(s)^2\Gamma(n+1-s)^2(xy)^s\,ds
=(n!)^2h_n(1/(xy)).
\tag{5.6}
\]

One can view this as ordinary Fourier inversion for
u -> exp(c*u)*h_n(exp(u)). The function is continuous and integrable,
and its Fourier transform is integrable by the exponential bound
following (5.4). Thus the inversion hypotheses hold.
The inversion convention is also recorded in DLMF Section 2.5,
equation (2.5.2), listed in the references below.

The two factorial factors in (5.4) and (5.6) cancel exactly.

### 5.4 The final real substitution

Set t=z/(1-z) in h_n(1/(xy)). Direct simplification gives

\[
h_n(1/(xy))
=(xy)^{n+1}
\int_0^1
\frac{z^n(1-z)^n}{[1-(1-xy)z]^{n+1}}\,dz.
\tag{5.7}
\]

Multiplying by the outside x^(m-1)y^(m-1) in (5.4) produces
x^(m+n)y^(m+n). This proves (5.1), including the shift m.

The normalization checks are exact identities:

- m=n=0 gives the triple integral 2*zeta(3), while B_(0,0)=zeta(3).
- m=n=1 gives Q_(1,1)=3x^2-2x and
  B_(1,1)=13*zeta(3)-125/8; hence the triple integral equals
  26*zeta(3)-125/4.

These checks are not used in place of the general derivation.

## 6. A growing shift with an exact global decay rate

Choose m=r and n=3r, for integers r>=1. Put

\[
P_r=Q_{r,3r},\qquad B_r=\mathcal B(P_r,P_r).
\]

The degree is 4r. With D=1-(1-xy)z, (5.1) becomes

\[
2B_r=\int_{[0,1]^3}\frac{\Phi(x,y,z)^r}{D}\,dx\,dy\,dz,
\]
\[
\Phi(x,y,z)=
x^4(1-x)^3y^4(1-y)^3
\left(\frac{z(1-z)}D\right)^3.
\tag{6.1}
\]

### 6.1 Exact maximization

Put u=sqrt(xy). For 0<x,y,z<1,

\[
(1-x)(1-y)\le(1-u)^2
\]

by x+y>=2*sqrt(xy). Also, direct one-variable maximization gives

\[
\frac{z(1-z)}{1-(1-u^2)z}\le\frac1{(1+u)^2},
\]

with equality at z=1/(1+u). Thus

\[
\Phi(x,y,z)\le
u^8\left(\frac{1-u}{1+u}\right)^6.
\]

The logarithmic derivative of the last expression is

\[
\frac8u-\frac{12}{1-u^2}.
\]

Its numerator changes sign at the unique positive root of
2u^2+3u-2=0, namely u=1/2. Equality throughout occurs at

\[
x=y=\frac12,\qquad z=\frac23.
\]

Therefore

\[
\boxed{\max\Phi=\frac1{2^8 3^6}=\frac1{186624}.}
\tag{6.2}
\]

Finally,

\[
\int_{[0,1]^3}\frac1D\,dx\,dy\,dz=2\zeta(3),
\]

by integrating z and then the geometric series. Hence

\[
\boxed{0<B_r\le\zeta(3)\,186624^{-r}
<\frac32\,186624^{-r}.}
\tag{6.3}
\]

The last inequality uses only the integral-test bound zeta(3)<3/2.

### 6.2 The lower root rate is also proved

The maximum in (6.2) is attained at an interior point. For every
epsilon>0 smaller than 1/186624, a neighborhood of that point has
positive volume, D bounded away from zero, and

\[
\Phi>186624^{-1}-\epsilon.
\]

Integrating over that fixed neighborhood gives a positive constant
times (186624^(-1)-epsilon)^r as a lower bound for 2B_r.
Together with (6.3), this proves

\[
\boxed{B_r^{1/r}\longrightarrow186624^{-1}.}
\tag{6.4}
\]

No steepest-descent asymptotic or unproved nonvanishing premise is needed.

## 7. Exact coefficient height of the new family

The nonzero coefficients of P_r, at degrees r+i, are

\[
c_{r,i}=(-1)^{3r-i}
\binom{3r}{i}\binom{4r+i}{3r},
\qquad 0\le i\le3r.
\]

Consequently its zeta coefficient is the positive integer

\[
\boxed{
A_r=\sum_{i=0}^{3r}
\binom{3r}{i}^2\binom{4r+i}{3r}^2.
}
\tag{7.1}
\]

The ratio of successive absolute coefficients is

\[
\frac{|c_{r,i+1}|}{|c_{r,i}|}
=\frac{(3r-i)(4r+i+1)}{(i+1)(r+i+1)}.
\]

The numerator minus denominator is strictly decreasing as a polynomial
in i>=0. The ratio is greater than 1 at i=2r-1 and less than 1 at i=2r.
Thus the maximum coefficient occurs at i=2r and equals

\[
\binom{3r}{r}\binom{6r}{3r}.
\]

It follows that

\[
\left[\binom{3r}{r}\binom{6r}{3r}\right]^2
\le A_r\le
(3r+1)\left[\binom{3r}{r}\binom{6r}{3r}\right]^2.
\tag{7.2}
\]

Only elementary polynomial-factor bounds are needed:

\[
\frac{(27/4)^r}{3r+1}\le\binom{3r}{r}\le(27/4)^r,
\qquad
\frac{64^r}{6r+1}\le\binom{6r}{3r}\le64^r.
\]

For the first, the largest term in the binomial distribution with
parameters 3r and 1/3 is its r-th term, and the 3r+1 terms sum to 1.
For the second, the central binomial coefficient is the largest of the
6r+1 coefficients whose sum is 2^(6r).

Since (27/4)*64=432, (7.2) proves

\[
\boxed{A_r^{1/r}\longrightarrow432^2=186624.}
\tag{7.3}
\]

Writing B_r=A_r*zeta(3)-R_r, the corresponding rational approximants
R_r/A_r therefore have the exact error root rate

\[
\boxed{
\left(\zeta(3)-\frac{R_r}{A_r}\right)^{1/r}
\longrightarrow186624^{-2}.
}
\tag{7.4}
\]

These are new readouts relative to the original determinant roots.
No equality with those original roots is asserted.

### An explicit first member

At r=1, the coefficient formula gives

\[
P_1(x)=-4x+30x^2-60x^3+35x^4,\qquad A_1=5741.
\]

In the rational formula (3.4), the diagonal harmonic sum is
11498923/1728 and the off-diagonal sum is -106505/432. Therefore

\[
R_1=\frac{3974981}{576},\qquad
B_1=5741\zeta(3)-\frac{3974981}{576}.
\]

Since ell_4=12, the exact cleared form is

\[
J_1=9920448\zeta(3)-11924943.
\]

Positivity and (6.3) imply

\[
0<J_1<\frac{1728\cdot(3/2)}{186624}=\frac1{72}.
\]

Dividing the two integer coefficients by 3 gives the primitive form

\[
\boxed{0<3306816\zeta(3)-3974981<\frac1{216}.}
\]

The remaining two coefficients are coprime by the Euclidean algorithm.
This example checks the normalization and illustrates the general
formulas. The all-order argument in Section 8 uses the full sequence,
not the existence of this one finite example.

## 8. The external arithmetic input and the small integer forms

The arithmetic theorem in Section 3 gives

\[
\ell_{4r}^3R_r\in\mathbb Z,\qquad
\ell_{4r}^3A_r\in\mathbb Z.
\]

The input used here is the prime number theorem in the equivalent form

\[
\log\ell_N=\psi(N)=N+o(N).
\tag{8.1}
\]

The finite equality log(ell_N)=psi(N) follows from the prime-power
factorization of the least common multiple. The asymptotic in (8.1)
is an external theorem. It is not supplied by the Euler ladder or the
finite paired readout.

DLMF Section 27.12 records PNT in its prime-counting form. To obtain
the version used here, partial summation gives
theta(x)=pi(x)*log(x)-int_2^x pi(t)/t dt=x+o(x).
The contribution of higher prime powers is
psi(x)-theta(x)=O(sqrt(x)*log(x)^2)=o(x), which gives (8.1).

Equations (6.4) and (8.1) give

\[
\boxed{
\bigl(\ell_{4r}^3B_r\bigr)^{1/r}
\longrightarrow\frac{e^{12}}{186624}<1.
}
\tag{8.2}
\]

The strict comparison can be certified without decimal approximations.
The exponential series gives

\[
e<\frac{65}{24}+\frac1{100}
=\frac{1631}{600},
\]

so e^2<15/2. Hence

\[
e^{12}<\left(\frac{15}{2}\right)^6
<2^8 3^6=186624,
\]

where the last inequality is equivalent to 5^6<2^14.

Thus the explicit positive forms

\[
J_r=\ell_{4r}^3(A_r\zeta(3)-R_r)
\]

tend to zero. If zeta(3)=a/b with b>0, then

\[
bJ_r=a\,\ell_{4r}^3A_r-b\,\ell_{4r}^3R_r
\]

is a positive integer tending to zero, a contradiction.

This is a complete classical-method small-form argument on paper,
using the stated standard analytic tools and PNT,
without assuming a cofinal residue event or an irrationality theorem.

The more precise quantitative assumption sufficient in place of (8.1) is

\[
\limsup_{N\to\infty}\frac{\log\ell_N}{N}
<\frac{\log186624}{12}.
\]

An arbitrary coarse exponential bound on ell_N does not suffice.
Any use of an AHVR/PNT module must prove or supply this exact kind of
LCM estimate; a mere method name is not that input.

## 9. Why zero shift returns Apéry, and what is different here

At m=0, (4.2) is the shifted Legendre polynomial

\[
Q_{0,n}(x)=\sum_{i=0}^n(-1)^{n-i}
\binom ni\binom{n+i}{i}x^i.
\]

Its paired zeta coefficient is

\[
A_{0,n}=\sum_{i=0}^n\binom ni^2\binom{n+i}{i}^2,
\]

exactly the Apéry integer sequence. Its square-Mellin rational function
is

\[
\left[
\frac{\prod_{j=1}^n(s-j)}
     {\prod_{i=0}^n(s+i)}
\right]^2.
\]

This is an algebraic identification, not an analogy.

There is also a finite rigidity statement. Suppose a nonzero rational
function F has only poles of order at most 2 at 0,-1,...,-n, is
O(s^(-2)) at infinity, and has double zeros at 1,...,n.
Multiplying F by prod_(i=0)^n(s+i)^2 leaves a polynomial of degree
at most 2n with those 2n zeros. Therefore

\[
F(s)=C
\left[
\frac{\prod_{j=1}^n(s-j)}
     {\prod_{i=0}^n(s+i)}
\right]^2.
\]

Thus maximal doubled orthogonality with precisely those consecutive
poles cannot produce a different construction: it forces the classical
square rational function.

For (m,n)=(r,3r), the pole interval is instead -r,...,-4r and the
coefficient polynomial has degree 4r. This avoids that literal zero-shift
identification and gives the different explicit coefficients (7.1).
However, the Mellin square, derivative summation, cubic clearing, and
positive Beukers-type triple integral are the same classical mechanism.
Changing these parameters does not establish structural independence.

There is an exact match to the primary Rhin-Viola family, not just a
similarity of shapes. In their equation (2.1), use

\[
h=k=r_{\rm RV}=m+n,\qquad j=l=q=s=n,
\]

and their derived parameter m_RV=k+r_RV-h=m+n. Their denominator
exponent q+h-r_RV+1 is then n+1, and their balance condition
j+q=l+s is automatic. This gives exactly (5.1). For the selected
sequence, their eight-parameter tuple is
(4r,3r,4r,3r,4r,3r,4r,3r). The family therefore lies explicitly
inside the established Rhin-Viola/Beukers architecture.

## 10. Formalization frontier and primary references

The logical components are now concrete and separate:

| Component | Paper content | Additional requirements for a formal bridge |
|---|---|---|
| Actual Euler/resolvent interface | Section 1 | Appropriate existing moment and operator declarations |
| Finite arithmetic edge | Sections 2-3 | Harmonic telescoping, integer LCM divisibility, finite sums |
| Explicit polynomial edge | Section 4 | Rodrigues coefficient formula or the equivalent rational Mellin identity |
| Analytic identification edge | Section 5 | Residue theorem, beta identities, justified Mellin/Fourier inversion |
| Global bound edge | Sections 6-7 | Real maximization, positive integrals, elementary binomial bounds |
| Arithmetic growth edge | Section 8 | PNT or the displayed sufficient LCM growth bound |
| Final receiver | Section 8 | Integrality plus a strictly positive sequence tending to zero |

A native pass for the Euler interface alone does not establish any
subsequent row. None of the new declarations in this table is asserted
to have been submitted or built by this note.

Primary references for the relationship to the classical literature:

1. F. Beukers, *A Note on the Irrationality of zeta(2) and zeta(3)*,
   Bulletin of the London Mathematical Society 11 (1979), 268-272.
   [Original article DOI](https://doi.org/10.1112/blms/11.3.268).

2. J. Arvesu and A. Soria-Lorente, *On Infinitely Many Rational
   Approximants to zeta(3)*, Mathematics 7 (2019), 1176.
   [Primary article](https://www.mdpi.com/2227-7390/7/12/1176).
   Its introduction records the Apéry binomial sequence and LCM/PNT
   comparison; its rational-function treatment documents the classical
   doubled-pole framework. It is not used as an imported irrationality
   theorem in the derivation above.

3. C. Viola, *Birational transformations and values of the Riemann
   zeta-function*, Journal de theorie des nombres de Bordeaux 15
   (2003), 561-592.
   [Author's research account](https://www.numdam.org/item/JTNB_2003__15_2_561_0/).
   This places parameterized double and triple integrals in the
   established Beukers-type framework. No historical novelty claim for
   the particular parameter choice above is made.

4. G. Rhin and C. Viola, *The group structure for zeta(3)*,
   Acta Arithmetica 97 (2001), 269-293.
   [Primary paper, equation (2.1)](https://www.math.ru.nl/~zudilin/zw/Rhin-Viola_AA_2001.pdf).
   Section 9 gives the exact specialization of their parameter family.

5. NIST Digital Library of Mathematical Functions,
   [Section 2.5: Mellin Transform Methods](https://dlmf.nist.gov/2.5),
   especially equation (2.5.2). The absolute convergence and inversion
   hypotheses for the specific use here are checked in Section 5.

6. NIST Digital Library of Mathematical Functions,
   [Section 27.12: Asymptotic Formulas for Primes](https://dlmf.nist.gov/27.12),
   especially its Prime Number Theorem paragraph. Section 8 explains
   the passage from prime counting to the LCM asymptotic used here.

