# Zeta(3): negative evaluation of the existing annihilator

## Status and scope

This is a new paper construction, with exact finite rational checks.
It is not a new Lean module and is not an irrationality proof.

The input is the actual normalized reciprocal-cube annihilator already
constructed in the project. Evaluating that same polynomial at -1 gives
a different rational readout, with a proved geometric error bound.
The direct primitive integer clearing is proved to fail: its exact
positive linear form grows without bound. Only a separate theorem about
reduced-denominator cancellation could rescue a small-form argument from
this construction. No Apéry irrationality theorem, irrationality measure,
or cofinal certificate is used.

Artifacts:

- [Exact arithmetic script](tools/zeta3_eta_reflection_probe.py)
- [Complete exact outputs, orders 1–10](ZETA3_ETA_REFLECTION_EXACT_RESULTS.jsonl)

The script imports the finite annihilator solve from
[zeta3_square_energy_probe.py](tools/zeta3_square_energy_probe.py).
It evaluates no numerical zeta value and invokes no Lean executable.

## 1. The input polynomial and moment functional

Let

\[
\nu(t)=\frac{(\log t)^2}{2}\quad(0<t<1),\qquad
\mathcal L(f)=\int_0^1f(t)\nu(t)\,dt.
\]

For each nonnegative integer k,

\[
\mathcal L(t^k)=\frac1{(k+1)^3}.
\tag{1.1}
\]

This identity follows by setting u=-log t and integrating the resulting
exponential integral twice by parts. All integrals used below converge:
polynomials are bounded on [0,1], nu is integrable, and
nu(t)/(1-t) behaves like (1-t)/2 at the right endpoint.

Let p_n(t)=sum_(i=0)^n c_(n,i)t^i be the existing normalized annihilator:

\[
p_n(1)=1,\qquad
\mathcal L(t^jp_n)=0\quad(0\le j<n).
\tag{1.2}
\]

These are exactly the project's reciprocal-cube equations, not additional
orthogonality assumptions.

The polynomial has degree exactly n. Otherwise it would be among the
polynomials to which it is orthogonal, giving L(p_n^2)=0. This contradicts
positivity, because p_n(1)=1. Positivity can equally be read as the
already proved positive definiteness of the finite cube Cauchy matrix.

### Negative evaluation is nonzero

\[
\boxed{p_n(-1)\ne0.}
\tag{1.3}
\]

If it were zero, p_n=(t+1)q with degree q<=n-1. Orthogonality would give

\[
0=\mathcal L(p_nq)=\mathcal L((1+t)q^2)>0,
\]

a contradiction. This argument needs no theorem about the locations of
the polynomial's roots.

## 2. A rational readout for eta(3)

Define

\[
\eta_3=\sum_{k=1}^{\infty}\frac{(-1)^{k-1}}{k^3}
      =\frac34\zeta(3)
      =\int_0^1\frac{\nu(t)}{1+t}\,dt.
\tag{2.1}
\]

The factor 3/4 follows by separating the even terms of the absolutely
convergent cube series. The integral identity follows from finite
geometric sums and dominated convergence; their absolute values are at
most 2, and nu is integrable.

Set

\[
q_n(t)=\frac{p_n(t)-p_n(-1)}{t+1}\in\mathbb Q[t],
\qquad
a_n=-\frac{\mathcal L(q_n)}{p_n(-1)},
\qquad
\widetilde r_n=\frac43 a_n.
\tag{2.2}
\]

The quotient is a polynomial of degree n-1 (zero at n=0), so a_n and
r-tilde_n are rational.

An entirely finite coefficient formula is available. Put

\[
h_i^-=\sum_{k=1}^{i}\frac{(-1)^{k-1}}{k^3},\qquad h_0^-=0.
\]

Polynomial division gives

\[
\boxed{
\widetilde r_n=
\frac43
\frac{\sum_{i=0}^n(-1)^ic_{n,i}h_i^-}
     {\sum_{i=0}^n(-1)^ic_{n,i}}.
}
\tag{2.3}
\]

This is a new readout of the existing polynomial. It does not redefine or
identify it with the original determinant root r_n.

## 3. Exact positive error and the minimum principle

The quotient q_n has degree below n, so

\[
0=\mathcal L(p_nq_n)
 =\int_0^1\frac{p_n(t)^2-p_n(-1)p_n(t)}{1+t}\nu(t)\,dt.
\]

Therefore

\[
\int_0^1\frac{p_n(t)^2}{1+t}\nu(t)\,dt
=p_n(-1)\int_0^1\frac{p_n(t)}{1+t}\nu(t)\,dt.
\tag{3.1}
\]

Combining this with (2.2) yields

\[
\boxed{
\zeta(3)-\widetilde r_n
=\frac4{3p_n(-1)^2}
 \int_0^1\frac{p_n(t)^2}{1+t}\nu(t)\,dt>0.
}
\tag{3.2}
\]

No irrationality premise is used to obtain strictness: the integrand is
nonnegative, its weight is positive on (0,1), and p_n is not zero.

There is also an exact minimum principle. Define

\[
\mathcal I(u)=\int_0^1\frac{u(t)^2}{1+t}\nu(t)\,dt,\qquad
f_n(t)=p_n(t)/p_n(-1).
\]

For every polynomial u of degree at most n with u(-1)=1, write
u-f_n=(t+1)v, where degree v<=n-1. The cross term vanishes:

\[
\int_0^1\frac{f_n(t)(u(t)-f_n(t))}{1+t}\nu(t)\,dt
=\frac{\mathcal L(p_nv)}{p_n(-1)}=0.
\]

Thus

\[
\boxed{\mathcal I(u)=\mathcal I(f_n)+\mathcal I(u-f_n),}
\tag{3.3}
\]
\[
\mathcal I(f_n)
=\min_{\deg u\le n,\ u(-1)=1}\mathcal I(u).
\tag{3.4}
\]

The minimum is unique.

### Exact positive consecutive differences

The admissible polynomial spaces are nested, so the approximants increase.
More precisely, define the rational polynomial

\[
v_n(t)=\frac{f_n(t)-f_{n+1}(t)}{t+1}.
\]

The two normalized polynomials have different degrees, so v_n is nonzero.
Completion at order n+1 gives the exact finite identity

\[
\boxed{
\widetilde r_{n+1}-\widetilde r_n
=\frac43\mathcal L((1+t)v_n(t)^2)>0.
}
\tag{3.5}
\]

The right side is a finite rational quadratic form, since L(t^k) is
given by (1.1). Consequently the positive increments can be computed
without knowing zeta(3).

For comparison, the same completion at the positive evaluation point
gives the original sequence's finite identity

\[
r_{n+1}-r_n=\mathcal L((1-t)w_n(t)^2)>0,\qquad
w_n=\frac{p_n-p_{n+1}}{1-t}.
\tag{3.6}
\]

These identities describe exact acceleration data; they do not supply a
denominator-growth estimate.

## 4. A geometric error bound with a fixed explicit integer sequence

Let T_n be the ordinary Chebyshev polynomial. The trial polynomial

\[
u_n(t)=\frac{T_n(2t-1)}{T_n(-3)}
\]

has degree n and value 1 at t=-1. On [0,1], its absolute value is at most
1/T_n(3). The minimum principle therefore gives

\[
\mathcal I(f_n)\le\frac{\eta_3}{T_n(3)^2}
<\frac1{T_n(3)^2},
\]

where eta_3<1 also follows directly from 1/(1+t)<1 and L(1)=1.
Hence

\[
\boxed{
0<\zeta(3)-\widetilde r_n
<\frac4{3T_n(3)^2}.
}
\tag{4.1}
\]

All T_n(3) are positive integers:

\[
T_0(3)=1,\quad T_1(3)=3,\quad
T_{n+1}(3)=6T_n(3)-T_{n-1}(3).
\]

With rho=3+2sqrt(2),

\[
T_n(3)=\frac{\rho^n+\rho^{-n}}2,
\]

so

\[
\boxed{
\zeta(3)-\widetilde r_n
<\frac{16}{3}\rho^{-2n}.
}
\tag{4.2}
\]

This proves geometric convergence of the new rational sequence to the
actual zeta value. The recurrence above belongs only to the Chebyshev
trial bound; no recurrence for the rational approximants has been
assumed or proved.

## 5. Exact integer clearing and an all-order obstruction

Choose the primitive integer coefficient polynomial A_n proportional to
p_n, with its sign chosen so that

\[
M_n=A_n(-1)>0.
\]

Let ell_n=lcm(1,...,n), with ell_0=1, and define

\[
B_n=\ell_n^3\sum_{i=0}^n(-1)^iA_{n,i}h_i^-\in\mathbb Z.
\tag{5.1}
\]

Integrality follows because every denominator k^3, k<=n, divides ell_n^3.
Equivalently, if Q_n=(A_n-M_n)/(t+1), then
B_n=-ell_n^3 L(Q_n).

The exact rational approximant is

\[
\boxed{
\widetilde r_n=\frac{4B_n}{3\ell_n^3M_n}.
}
\tag{5.2}
\]

Thus the direct positive denominator is

\[
D_n=3\ell_n^3M_n.
\]

Its exact positive linear form is

\[
\boxed{
D_n\zeta(3)-4B_n
=\frac{4\ell_n^3}{M_n}
 \int_0^1\frac{A_n(t)^2}{1+t}\nu(t)\,dt.
}
\tag{5.3}
\]

The factor 3 in D_n is necessary; it comes from zeta(3)=4 eta_3/3.

The geometric estimate alone gives

\[
0<D_n\zeta(3)-4B_n
<\frac{4\ell_n^3M_n}{T_n(3)^2}.
\tag{5.4}
\]

An earlier draft proposed convergence to zero of
ell_n^3 M_n/T_n(3)^2 as a possible sufficient arithmetic condition.
That condition is **provably false for this family**. The argument below
also proves that the exact unreduced form, not merely its Chebyshev upper
bound, grows without bound.

### 5.1 Root locations and the primitive leading coefficient

The orthogonality equations imply that p_n has exactly n simple roots
x_1,...,x_n in (0,1). Here is a direct proof. Take the distinct roots of
odd multiplicity in (0,1), and form their product polynomial q. If their
number were below n, then p_n q would have constant sign on (0,1) and
would not be zero. Positivity of nu would give L(p_n q) nonzero, contrary
to orthogonality. Degree n then forces n distinct simple interior roots,
with no other roots.

Write kappa_n for the absolute value of the leading integer coefficient of
A_n. Therefore, for n>=1,

\[
M_n=\kappa_n\prod_{i=1}^{n}(1+x_i),\qquad
\kappa_n<M_n<2^n\kappa_n.
\tag{5.5}
\]

There is an exact divisibility constraint:

\[
\boxed{\left(\frac{\ell_{2n}}{\ell_n}\right)^3\mid\kappa_n.}
\tag{5.6}
\]

For completeness, the ratio ell_(2n)/ell_n is squarefree: doubling the
LCM range increases each prime exponent by at most one. For a prime p
in this ratio, choose its new power q=p^h in (n,2n]. Use the annihilator
row j=q-n-1:

\[
\sum_{i=0}^n\frac{A_{n,i}}{(i+q-n)^3}=0.
\]

The last denominator is q^3. If K is the LCM of the integers q-n,...,q,
then K/q is a p-unit, while K/(i+q-n) is divisible by p for every i<n.
Multiplication by K^3 shows p^3 divides the leading coefficient.
Multiplication over the distinct primes proves (5.6). In particular,

\[
\ell_n^3\kappa_n\ge\ell_{2n}^3.
\tag{5.7}
\]

The elementary LCM bound

\[
\ell_m\ge2^{m-1}\qquad(m\ge1)
\tag{5.8}
\]

needs no prime number theorem. For each k=0,...,m-1, the integer
m*choose(m-1,k) divides ell_m: its contribution at each prime power
q=p^h is

\[
\lfloor m/q\rfloor-\lfloor k/q\rfloor
-\lfloor(m-1-k)/q\rfloor\in\{0,1\}.
\]

Powers q>m contribute zero. Summing
choose(m-1,k)<=ell_m/m gives (5.8).

For n>=1, since T_n(3)<=rho^n, where rho=3+2sqrt(2),
equations (5.5)–(5.8) give

\[
\boxed{
\frac{\ell_n^3M_n}{T_n(3)^2}
\ge\frac18\left(\frac{64}{(3+2\sqrt2)^2}\right)^n
\longrightarrow\infty.
}
\tag{5.9}
\]

Thus the proposed vanishing criterion is impossible, even on an
unbounded subsequence.

### 5.2 Exact monic comparison norm, derived by finite Rodrigues algebra

For the weight (1-t)^2/2 on [0,1], the least squared norm of a monic
degree-n polynomial is

\[
\boxed{
h_n=\frac1{2(2n+3)\binom{2n+2}{n}^{\!2}}.
}
\tag{5.10}
\]

No Jacobi norm formula is assumed. Define

\[
R_n(t)=\frac{(-1)^n}{n!(1-t)^2}
 \frac{d^n}{dt^n}\left[t^n(1-t)^{n+2}\right].
\]

Leibniz's rule shows this is a polynomial: after n derivatives there is
still a factor (1-t)^2. Its degree is n and its leading coefficient is
C_n=choose(2n+2,n).

For every polynomial q of degree below n, integrating by parts n times
proves

\[
\int_0^1(1-t)^2R_n(t)q(t)\,dt=0.
\]

All boundary terms vanish, since t^n(1-t)^(n+2) and its derivatives of
order below n vanish at both endpoints. Applying the same calculation
with q=R_n gives

\[
\int_0^1(1-t)^2R_n(t)^2\,dt
=C_n\int_0^1t^n(1-t)^{n+2}\,dt
=\frac1{2n+3}.
\]

The last beta integral is n!(n+2)!/(2n+3)!, obtained by n ordinary
integrations by parts. The monic polynomial R_n/C_n is orthogonal to
all lower-degree polynomials. Expanding any other monic polynomial
about it proves the minimum formula (5.10).

The elementary estimate C_n<=4^(n+1) gives

\[
h_n\ge\frac1{32(2n+3)16^n}.
\tag{5.11}
\]

### 5.3 The exact unreduced positive form diverges

Put J_n=D_n*zeta(3)-4B_n. Since 1/(1+t)>1/2 on (0,1),
equation (5.3) yields

\[
J_n>\frac{2\ell_n^3}{M_n}\mathcal L(A_n^2).
\]

The elementary inequality -log t>=1-t implies
nu(t)>=(1-t)^2/2. By the monic minimum,

\[
\mathcal L(A_n^2)\ge\kappa_n^2h_n.
\]

For n>=1, combining this with M_n<=2^n kappa_n, (5.7), (5.8),
and (5.11) proves

\[
\begin{aligned}
J_n
&>\frac{2\ell_n^3\kappa_n^2h_n}{M_n}\\
&\ge\frac{2\ell_{2n}^3h_n}{2^n}\\
&\ge\boxed{\frac{2^{n-7}}{2n+3}}
\longrightarrow\infty.
\end{aligned}
\tag{5.12}
\]

This is an all-order obstruction to the exact **unreduced** small-form
argument, independent of the finite experiments.

### 5.4 What remains open after this obstruction

Cancellation must be treated separately. With

\[
g_n=\gcd(4B_n,D_n),\quad
P_n=4B_n/g_n,\quad Q_n^{\rm red}=D_n/g_n,
\]

the actual reduced denominator is Q_n^red, and its positive form is
J_n/g_n. The lower bound (5.12) does not control that quotient, because
no adequate all-order upper bound on the cancelling gcd g_n has been
proved here. A reduced-form argument would require a new theorem about
that cancellation or a genuinely different integer normalization.

## 6. Rational error enclosures and exact checks through order 10

Define the positive rational number

\[
H_n=\mathcal L(A_n^2)
=\sum_{i,j=0}^n\frac{A_{n,i}A_{n,j}}{(i+j+1)^3}.
\]

Since 1/2<1/(1+t)<1 on (0,1),

\[
\boxed{
\frac{2H_n}{3M_n^2}
<\zeta(3)-\widetilde r_n
<\frac{4H_n}{3M_n^2}.
}
\tag{6.1}
\]

These are strict, entirely rational error bounds. They permit exact
denominator-versus-error checks without evaluating zeta(3).

The first approximants are

\[
\widetilde r_1=\frac{32}{27},\qquad
\widetilde r_2=\frac{14796}{12313},\qquad
\widetilde r_3=\frac{360105595484}{299577141549}.
\]

The exact script checks the annihilator equations, primitive coefficient
gcd, quotient identity, finite orthogonality L(A_n Q_n)=0, and integrality
of B_n. The complete numerators and denominators are in the linked JSONL.

The last column below displays a rational lower bound on
Q_n^red*(zeta(3)-r-tilde_n), rounded only for presentation.

| n | Reduced denominator bits | D_n / Q_n^red | Rational lower-bound display |
|---:|---:|---:|---:|
| 1 | 5 | 1 | 0.3045267489 |
| 2 | 14 | 24 | 3.3959507296 |
| 3 | 39 | 8 | 2.2129763e6 |
| 4 | 61 | 864 | 3.2417316e11 |
| 5 | 107 | 32 | 5.3830033e23 |
| 6 | 142 | 2592 | 8.1954829e32 |
| 7 | 202 | 864 | 2.6194219e49 |
| 8 | 256 | 2592 | 1.1190266e64 |
| 9 | 327 | 32 | 9.9324688e83 |
| 10 | 392 | 288 | 1.1367586e102 |

For example, the exact lower bound at order 2 is

\[
Q_2^{\rm red}(\zeta(3)-\widetilde r_2)
>\frac{2240054}{659625}>1.
\]

The same strict inequality above 1 is certified by exact fractions at
every checked order 2–10. At those orders, the standard argument requiring
this particular positive reduced linear form to be less than 1 is
unavailable. The all-order theorem (5.12) concerns the unreduced form.
These checks do not prove an asymptotic lower bound for the reduced form,
and they do not exclude an alternative modular use of the forms.

## 7. Relationship to the earlier route and to Apéry

The construction reuses exactly the existing cube-moment orthogonal
polynomial. The change is the evaluation point and second-kind readout:
eta(3) at -1 replaces zeta(3) at +1. It is an ordinary orthogonal-polynomial
minimum argument, and its formulas were derived directly from the
reciprocal-cube moment equations.

No Apéry recurrence, Apéry coefficients, or established irrationality
result is used. Conversely, an exponentially good real approximation is
not yet an independent irrationality proof. Primitive coefficient
divisibility now proves that the unreduced positive form diverges.
Any further small-form attempt with this sequence must confront
reduced-denominator cancellation; it cannot rely on the disproved
vanishing criterion for the direct clearing.

The original determinant roots and their arithmetic gate G remain
unchanged. This new sequence provides another explicit candidate family,
not a proof of G.

---

# Appendix: contiguous cube blocks cannot instantiate the lacunary family

## A. Precise impossibility statement

Let b>=2 and d>=2 be integers, z=c/e>=0 rational with e>0, and let N_j be
strictly increasing positive integers. There do not exist positive
integers w_j satisfying

\[
\frac{\log(1+w_j)}{d^j}\longrightarrow0
\]

and the exact identities

\[
\boxed{
\sum_{m=N_j}^{N_{j+1}-1}\frac1{m^3}
=\frac{w_j}{b^{d^j}+z}
\quad\text{for every }j.
}
\tag{A.1}
\]

This covers the d>=3 family in the new family certificate. It rules out
this exact contiguous-block identification only.

## B. Tail domination fixes the block endpoints

Write a_j for the positive block sum. The integer lower bound w_j>=1 and
the uniform subexponential upper bound on the weights imply

\[
\frac{\log a_j}{d^j}\longrightarrow-\log b.
\tag{B.1}
\]

For a sufficiently small fixed epsilon>0, all sufficiently late terms
satisfy a_k<=exp(-(log b-epsilon)d^k), while
a_j>=1/(2b^(d^j)). Since d>1, it follows that

\[
\sum_{k>j}a_k=o(a_j),\qquad
\sum_{k\ge j}a_k\sim a_j.
\tag{B.2}
\]

The distinction between the two sums is important: the strictly later
tail is negligible, not asymptotic to a_j.

Because the blocks are consecutive and N_j tends to infinity,

\[
\sum_{k\ge j}a_k=\sum_{m=N_j}^{\infty}\frac1{m^3}
\sim\frac1{2N_j^2}.
\]

Consequently,

\[
\frac{\log N_j}{d^j}\longrightarrow\frac{\log b}{2},
\qquad
\frac{N_{j+1}}{N_j}\longrightarrow\infty.
\tag{B.3}
\]

## C. One large prime forces an incompatible denominator

Set M=N_(j+1)-1. For sufficiently large M, Bertrand's theorem gives a
prime p with M/2<p<M. One exact endpoint argument is to apply Bertrand to
floor(M/2). Its prime is greater than M/2 because it is an integer; it is
less than M because an even endpoint 2 floor(M/2)>=4 cannot be prime.

A primary formal source is the pinned
[Mathlib Bertrand theorem](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/Bertrand.lean),
in particular Nat.exists_prime_lt_and_le_two_mul.

By (B.3), eventually p>N_j. Also 2p>M. Hence the only index in the block
divisible by p is m=p itself. Write the sum of all other terms as u/v with
p not dividing v. Then

\[
a_j=\frac1{p^3}+\frac uv
=\frac{v+p^3u}{p^3v}.
\]

The numerator is nonzero modulo p. Thus the p-adic valuation of a_j is
exactly -3, and its reduced denominator is at least p^3.

On the other hand, (A.1) writes a_j as

\[
a_j=\frac{ew_j}{e b^{d^j}+c},
\]

so its reduced denominator is at most e b^(d^j)+c. Taking logarithms,

\[
3\log p\le\log(e b^{d^j}+c).
\tag{C.1}
\]

But log p=log N_(j+1)+O(1). Dividing (C.1) by d^j and using (B.3) gives

\[
\frac{3d}{2}\log b\le\log b,
\]

a contradiction for d>=2.

The same argument works for integer reciprocal powers s>1: the
incompatible lower coefficient becomes sd/(s-1)>1.

## D. Boundary of the obstruction

The theorem excludes simple exact regrouping of the ordinary positive
cube series into consecutive lacunary blocks with the specified integer
weights. It does not exclude:

- a different exact spectral or trace identity;
- signed transformations;
- non-contiguous regroupings with additional structure;
- a different arithmetic construction of lacunary terms.

An identity of one of those other kinds would need its own exact proof.
Neither the original nonlacunary spectrum nor geometric convergence of
the reflected determinant sequence supplies such an identity.

