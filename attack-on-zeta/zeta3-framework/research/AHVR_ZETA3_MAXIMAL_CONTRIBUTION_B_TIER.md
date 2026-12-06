# Maximizing AHVR and AHVRPNT in the zeta(3) irrationality proof

Branch: none  
Target: B-Tier  
Date: 6 December 2026

## Result and evidence status

The strongest reduction obtained in this investigation is an exact arithmetic spectral readout. Full AHVR can supply a positive measure on the actual zero ordinates, remove every prime-power term from a specially constructed test, and identify the remaining zero sum as a rational affine expression in zeta(3). A coefficient normalization gives a cubic LCM denominator with index N rather than 2N+1.

This is a larger contribution than replacing ordinary PNT by an AHVR denominator estimate. The arithmetic realization, which was open in the preceding report, is now explicit.

It is not yet a replacement proof of irrationality. The unresolved requirement is an asymptotic family of nonzero readouts that becomes small after arithmetic clearing. A proved norm obstruction rules out one tempting way of satisfying that requirement. A second construction uses all characters of a prime modulus to enlarge the interval on which the prime terms disappear; its conductor cost must also be included.

All new conclusions here are mathematical B-Tier derivations from the supplied inputs. The source interfaces were inspected at the exact AHVRPNT source revision specified below. No new Lean compilation, kernel audit, or final certification is claimed.

## 1. Keep the two supplied inputs distinct

The weak AHVRPNT input is convergence against each fixed continuous compactly supported real test at the moving abscissa

\[
\sigma_X=\frac12+\frac1{\sqrt{\log X}}.
\]

It gives the cofinal denominator estimate already established in the previous report:

\[
\forall c>1\ \forall N_0\ \exists n\ge N_0:
\qquad \log d_n<cn,
\qquad d_n=\operatorname{lcm}(1,\ldots,n).
\tag{1}
\]

In particular,

\[
\forall N_0\ \exists n\ge N_0:\qquad d_n^3<21^n.
\tag{2}
\]

Only one fixed quadratic bump and an Abel-summation contradiction are needed for that adapter. It does not derive ordinary PNT as an intermediate theorem.

The full AHVR input supplies more structure. For each primitive character, it gives the Poisson representation

\[
\Re R_\chi\!\left(\frac12+a+it\right)
=
\int_{\mathbb R}
\frac{a}{a^2+(t-\gamma)^2}\,d\mu_\chi(\gamma),
\qquad a>0,
\tag{3}
\]

where \(\mu_\chi\) counts the actual critical-line zeros with their analytic multiplicities, and

\[
\int_{\mathbb R}\frac{d\mu_\chi(\gamma)}{1+\gamma^2}<\infty.
\tag{4}
\]

The source hooks are the witness's reference summability, poissonIdentity_of_characterWitness, and multiplicity_eq_spectral_fiber. The weak compact-test input alone is not being promoted to these full-resolvent statements.

For the special prime-erasing tests below, (3), (4), and the absolutely convergent Euler formula in Re(s)>1 suffice. A global raw prime-error estimate and a moving-cutoff limiting argument are unnecessary.

## 2. Two-character construction: exact prime erasure and exact zeta(3) arithmetic

Let \(\chi_1\) be the conductor-one principal character and \(\chi_4\) the primitive odd character modulo four. Set

\[
\mu=\mu_{\chi_1}+\mu_{\chi_4}.
\]

The paired archimedean correction is

\[
G(s)=C_{\chi_1}(s)+C_{\chi_4}(s)
=\operatorname{digamma}(s+1)-\log\pi.
\tag{5}
\]

This follows from the digamma duplication and recurrence identities. For real s>1, the paired completed response satisfies

\[
R(s)=G(s)+\frac1{s-1}
-\sum_{m\ge2}(1+\chi_4(m))\Lambda(m)m^{-s}.
\tag{6}
\]

The principal pole occurs once. The conductor-four character has no such pole.

### 2.1 Build the test in the Fourier variable

Put \(L=\log2\), and choose

\[
W(z)=\sum_{n=2}^{N}c_nz^n.
\]

For \(0\le v<L\), define

\[
r(v)=2e^{-v}-1,
\]

\[
h_W(v)=e^{-v/2}W(r(v)^2)\log^2r(v).
\tag{7}
\]

Extend h evenly, put h(0)=0, and put h=0 for |v|>=L. Define

\[
f_W(t)=\frac1\pi\int_0^L h_W(v)\cos(tv)\,dv.
\tag{8}
\]

The normalization is

\[
h_W(v)=\int_{\mathbb R}f_W(t)\cos(tv)\,dt.
\tag{9}
\]

Near v=L, the lowest allowed power gives behavior at least of order
\((L-v)^4\log^2(L-v)\). Near zero,

\[
h_W(v)=4W(1)v^2+
\bigl(2W(1)-16W'(1)\bigr)v^3+O(v^4).
\]

The even extension is C2, its endpoint derivatives through order three vanish at L, and its piecewise fourth derivative is integrable. Four integrations by parts therefore give

\[
f_W(t)=O_W(t^{-4}).
\tag{10}
\]

Consequently the spectral integral is absolutely convergent by (4).

Every integer m>=2 satisfies

\[
h_W(\log m)=0.
\tag{11}
\]

At m=2 this is the vanishing endpoint; for m>2 it is the support condition. Thus every prime-power term disappears exactly, including at a finite cutoff. No prime asymptotic is needed for this cancellation.

Also \(\int f_W=h_W(0)=0\), so the constant terms involving Euler's constant, the conductor logarithm, and log(pi) vanish in the archimedean pairing.

### 2.2 Justify the noncompact readout directly from full AHVR

For complex epsilon, put

\[
f_{W,\varepsilon}(t)
=\frac1\pi\int_0^L h_W(v)e^{-\varepsilon v}\cos(tv)\,dv.
\]

For real epsilon>0, this is the convolution of f_W with the normalized Poisson kernel. Full AHVR gives

\[
\int f_W(t)\Re R(1/2+\varepsilon+it)\,dt
=\pi\mu(f_{W,\varepsilon}).
\]

For epsilon>1/2 the Euler formula is absolutely convergent. Equation (11) kills the prime series and gives

\[
\pi\mu(f_{W,\varepsilon})
=
-\int_0^L
\frac{h_W(v)e^{-(3/2+\varepsilon)v}}{1-e^{-v}}\,dv
+\int_0^L h_W(v)e^{(1/2-\varepsilon)v}\,dv.
\tag{12}
\]

Both sides are entire in epsilon. On every compact set of complex epsilon values, integration by parts gives a uniform bound

\[
|f_{W,\varepsilon}(t)|\le C(1+t^2)^{-2}.
\]

Reference summability permits holomorphic integration against mu. The finite-interval integrals on the right are entire because h(v)/(1-e^{-v})=O(v) at zero. The identity theorem extends (12) to epsilon=0.

This supplies the whole-line readout without silently applying compact-test convergence to a noncompact test, and without an unproved interchange involving changing tests.

### 2.3 Evaluate the surviving terms

At epsilon=0, substitute \(r=2e^{-v}-1\). One obtains

\[
\pi\mu(f_W)
=
\int_0^1 W(r^2)\log^2r
\left(\frac12-\frac{2r}{1-r^2}\right)\,dr.
\tag{13}
\]

For W(z)=z^n,

\[
\frac12\int_0^1r^{2n}\log^2r\,dr
=\frac1{(2n+1)^3},
\]

while

\[
2\int_0^1\frac{r^{2n+1}\log^2r}{1-r^2}\,dr
=\frac12\bigl(\zeta(3)-H_n^{(3)}\bigr).
\]

Therefore

\[
\boxed{
\pi\mu(f_W)=
\sum_{n=2}^N\frac{c_n}{(2n+1)^3}
-\frac12\left(
W(1)\zeta(3)-\sum_{n=2}^N c_nH_n^{(3)}
\right).
}
\tag{14}
\]

Here \(H_n^{(3)}=\sum_{k=1}^n k^{-3}\). This is an exact rational affine realization of the target as an AHVR spectral statistic.

### 2.4 Absorb the odd denominators into the coefficients

Choose integers b_n and set

\[
c_n=(2n+1)^3b_n.
\tag{15}
\]

Equivalently, if \(\Theta=z\,d/dz\) and \(B(z)=\sum b_nz^n\), choose
\(W=(2\Theta+1)^3B\).

Now the first sum in (14) is an integer. Let

\[
J_W=
\sum_n c_nH_n^{(3)}+2\sum_n b_n.
\]

Then

\[
2\pi\mu(f_W)=J_W-W(1)\zeta(3),
\tag{16}
\]

and \(d_N^3J_W\) is an integer. Thus

\[
\boxed{
2\pi d_N^3\mu(f_W)=B_N-A_N\zeta(3),
\qquad A_N,B_N\in\mathbb Z,
}
\tag{17}
\]

with \(A_N=d_N^3W(1)\). The target is retained when W(1) is nonzero.

This lowers the safe denominator index from 2N+1 to N. It is an actual arithmetic normalization, not an estimate.

## 3. What remains for an irrationality proof

For a sequence of the normalized polynomials above, it would suffice to prove

\[
\mu(f_{W_N})\ne0
\tag{18}
\]

at the indices used, and

\[
d_N^3|\mu(f_{W_N})|\longrightarrow0
\tag{19}
\]

along an unbounded sequence.

The final argument is short. If \(\zeta(3)=p/q\), then q times the right side of (17) is an integer. Equations (18) and (19) make its absolute value strictly between zero and one eventually, a contradiction.

For example, an all-index estimate

\[
0<|\mu(f_{W_N})|\le C\rho^N,\qquad \rho<1/21,
\]

would combine with the cofinal AHVRPNT bound (2). The same index must satisfy nonvanishing and the denominator bound: two unrelated cofinal index sets cannot simply be intersected.

More generally, (1) allows any exponential decay strictly faster than e^{-3N}, provided it holds at the appropriate indices.

The target construction has therefore been reduced to an explicit coefficient family and a nonzero signed spectral estimate. Neither the full AHVR representation nor weak AHVRPNT by itself has yet supplied that family.

## 4. A proved obstruction: making the entire cleared test small will not work here

Let

\[
M_W=\sup_{t\in\mathbb R}(1+t^2)|f_W(t)|.
\]

Because \(\int f_W=0\),

\[
\begin{aligned}
|h_W(v)|
&=\left|\int f_W(t)(\cos(vt)-1)\,dt\right|\\
&\le M_W\int\frac{1-\cos(vt)}{1+t^2}\,dt\\
&=\pi M_W(1-e^{-v}),\qquad v\ge0.
\end{aligned}
\tag{20}
\]

With \(r=2e^{-v}-1\), use \(\log^2r\ge(1-r)^2\) to obtain

\[
M_W\ge\frac{\sqrt2}{\pi}(1-r)|W(r^2)|,\qquad0\le r\le1.
\]

Set \(Q(r)=(1-r)W(r^2)\). It has degree at most 2N+1 and
\(Q'(1)=-W(1)\). Markov's polynomial inequality on [0,1] gives

\[
\boxed{
M_W\ge
\frac{|W(1)|}{\sqrt2\pi(2N+1)^2}.
}
\tag{21}
\]

For an integer polynomial with W(1) nonzero, even the elementary bound d_N>=N yields

\[
d_N^3M_W\ge
\frac{N^3}{\sqrt2\pi(2N+1)^2}\longrightarrow\infty.
\tag{22}
\]

Thus bounding the readout only by the reference-measure norm times the norm of the cleared test cannot establish (19). This is a proved failure of that proposed method for this family.

### A fixed zero-free interval does not remove this obstruction

These tests have fixed Fourier support [-log2,log2]. For the particular kernels, complex integration by parts gives

\[
|(1+z^2)f_W(z)|\le
C_W(1+|z|)^{-2}e^{(\log2)|\Im z|}.
\]

A maximum-modulus argument on the plane slit along the two rays outside [-T,T] gives

\[
\sup_{\mathbb R}(1+t^2)|f_W(t)|
\le
e^{T\log2}
\sup_{|t|\ge T}(1+t^2)|f_W(t)|.
\tag{23}
\]

For T=3 the factor is 8. Therefore omitting a fixed central spectral gap cannot make the absolute weighted norm of the cleared test tend to zero either.

For completeness, write \(g(z)=(1+z^2)f_W(z)\) and
\(w(z)=i\sqrt{T^2-z^2}\) on the slit domain. Then Im(w)>=|Im(z)|, and
\(g(z)e^{i(\log2)w(z)}\) tends to zero at infinity and has boundary modulus bounded by the exterior supremum. The maximum-modulus principle proves (23).

These bounds do not rule out cancellation in the actual discrete spectral sum, nor a sharper primitive denominator than multiplying the entire test by d_N^3.

## 5. Using all characters: move the prime-free boundary from 2 to an arbitrary prime q

This construction makes explicit use of the universal character scope of full AHVR.

Let q be an odd prime. Let \(\mu_{\Sigma,q}\) be the sum of the conductor-one principal zero measure and the zero measures of every nonprincipal character modulo q. The nonprincipal characters modulo a prime are primitive.

Character orthogonality gives the arithmetic coefficient

\[
a_q(m)=
\begin{cases}
q-1,&m\equiv1\pmod q,\\
1,&q\mid m,\\
0,&\text{otherwise}.
\end{cases}
\tag{24}
\]

The value 1 for multiples of q comes from the conductor-one principal character. It must not be dropped.

In particular, \(a_q(m)=0\) for 2<=m<q. Define the positive normalized measure

\[
\mu_q=\frac2{q-1}\mu_{\Sigma,q}.
\]

There are equally many even and odd characters, and replacing the imprimitive principal character by conductor one preserves parity. Digamma duplication gives the normalized response

\[
R_q(s)=G(s)+\frac{3-q}{q-1}\frac1s
+\frac2{q-1}\frac1{s-1}
+\kappa_q-\frac2{q-1}\sum_{m\ge2}a_q(m)\Lambda(m)m^{-s}.
\tag{25}
\]

Here \(\kappa_q=((q-2)/(q-1))\log q-\log2\). The constant vanishes in a zero-mean test pairing, but is retained when computing the reference spectral mass. The additional 1/s term is essential.

Choose a polynomial

\[
W(r)=\sum_{n=4}^{N}c_nr^n.
\]

For \(0\le v<\log q\), put

\[
r=\frac{qe^{-v}-1}{q-1},
\]

\[
h_{q,W}(v)=
e^{-v/2}\bigl(1+(q-1)r\bigr)W(r)\log^2r.
\tag{26}
\]

Extend evenly and by zero; define f by the inverse cosine transform as before. The endpoint regularity again gives decay O(t^{-4}). Orthogonality removes the frequencies below log(q), and Fourier support removes those at or above log(q), including the vanishing endpoint. Thus all prime-power terms disappear.

The same entire-epsilon continuation argument justifies the spectral readout. Substitution gives

\[
\begin{aligned}
\pi\mu_q(f_{q,W})
=\int_0^1 W(r)\log^2r
\left[
q+1+\frac2q+
\left(2-\frac2q\right)r-\frac q{1-r}
\right]\,dr.
\end{aligned}
\tag{27}
\]

Define

\[
A=W(1),\quad
H_W=\sum_n c_nH_n^{(3)},\quad
U=\sum_n\frac{c_n}{(n+1)^3},\quad
V=\sum_n\frac{c_n}{(n+2)^3}.
\]

Then the exact arithmetic identity is

\[
\boxed{
\frac{\pi}{2q}\mu_q(f_{q,W})
=
H_W-A\zeta(3)
+\left(1+\frac1q+\frac2{q^2}\right)U
+\left(\frac2q-\frac2{q^2}\right)V.
}
\tag{28}
\]

This genuinely enlarges the available frequency interval. It does not automatically make the readout small: the exact dependence on q is displayed on the right.

### Arithmetic cost and cancellation choices

Taking

\[
c_n=(n+1)^3(n+2)^3b_n,\qquad b_n\in\mathbb Z,
\]

makes U and V integers and leaves H_W cleared by d_N^3. A safe common clearer is then

\[
q^2d_N^3.
\tag{29}
\]

The sharper general common clearer is lcm(q^2,d_N^3). In particular, if q<=N then q^2 already divides d_N^3. If q>N, the q^2 factor is generically additional. Any claimed gain from taking q large must include it or prove that it cancels.

The q^2 cost can be removed constructively without removing the target. Let

\[
\Theta=r\,d/dr,\qquad
B(r)\in r^4(1-r)^4\mathbb Z[r],
\qquad
W=(\Theta+1)^3(\Theta+2)^3B.
\tag{29a}
\]

Then

\[
U=(\Theta+2)^3B(1)=0,\qquad
V=(\Theta+1)^3B(1)=0.
\]

The endpoint zero of order four kills these two cubic differential expressions. The operator defining W has order six, so W(1) need not vanish. Equation (28) becomes

\[
\boxed{
\frac{\pi}{q(q-1)}\mu_{\Sigma,q}(f_{q,W})
=H_W-W(1)\zeta(3)
}
\tag{29b}
\]

for every odd prime q, and d_N^3 clears the arithmetic with no extra conductor denominator.

An explicit example, obtained by dividing the result for B=r^4(1-r)^4 by 24, still has integer coefficients:

\[
W(r)=1125r^4-12348r^5+43904r^6-62208r^7+30375r^8.
\]

Here U=V=0, W(1)=848, and

\[
H_W=\frac{67097007479}{65856000}.
\]

The corresponding form is approximately -0.5. It is an exact working example of conductor-independent arithmetic, not a small-form family.

### A uniform obstruction survives conductor amplification

The all-character construction does not evade the global absolute-norm obstruction. Write

\[
M_{q,W}=\sup_t(1+t^2)|f_{q,W}(t)|.
\]

Because h(0)=0, equation (20) still applies. On r in [1/2,1], set
z=e^{-v}=(1+(q-1)r)/q. Then

\[
h_{q,W}(v)=qz^{3/2}W(r)\log^2r.
\]

Using z>=1/2 and Markov's inequality for (1-r)W(r) on [1/2,1] gives

\[
\boxed{
\frac{M_{q,W}}q
\ge\frac{|W(1)|}{8\sqrt2\pi(N+1)^2},
}
\tag{29c}
\]

uniformly in q. Consequently d_N^3 M_{q,W}/q cannot tend to zero for integral W retaining a nonzero target coefficient, even if q grows with N.

There is an explicit uniform mass bound

\[
\int\frac{d\mu_q(t)}{1+t^2}<\log q+1.
\]

It follows directly from Euler's formula at s=3/2 and nonnegative aggregate prime coefficients; no uniform-in-conductor raw PNT estimate is assumed. The resulting bound

\[
\left|\frac{\pi}{2q}\mu_q(f_{q,W})\right|
\le\frac{\pi}{2q}(\log q+1)M_{q,W}
\]

therefore cannot provide cleared decay through its right-hand side. The normalized kernel f/q also does not disappear merely by increasing q.

The gap in Section 6 belongs to the conductor-one/conductor-four pair. It must not be transported to this enlarged measure, for which no conductor-uniform fixed zero-free interval has been established.

Character amplification and the endpoint cancellation (29a) give many spectral representations of the same exact arithmetic form. Their remaining possible benefit must come from cancellation-sensitive spectral estimates or sharper arithmetic normalization, not from bandwidth alone.

## 6. A second route: rational resolvent filters with fully explicit positivity conditions

The prime-free kernels are signed. A complementary construction supplies positivity automatically when two rational polynomial inequalities hold.

Let

\[
P(x)=\sum_{r=2}^{R}\alpha_rx^r,\qquad\alpha_r\in\mathbb Z,
\]

\[
K_a(t)=\frac a{a^2+t^2},
\qquad
f_P(t)=\sum_{r=2}^{R}\alpha_rK_{r-1/2}''(t),
\]

where differentiation is with respect to a:

\[
K_a''(t)=\frac{2a(a^2-3t^2)}{(a^2+t^2)^3}.
\]

Twice differentiating (6) gives

\[
\boxed{
B_P-2P(1)\zeta(3)
=
\mu(f_P)+
\sum_{m\ge2}(1+\chi_4(m))\Lambda(m)(\log m)^2P(1/m),
}
\tag{30}
\]

where

\[
B_P=2\sum_r\alpha_r
\left(H_r^{(3)}+\frac1{(r-1)^3}\right).
\tag{31}
\]

Both coefficients are cleared by d_R^3.

### 6.1 A spectral gap from full AHVR and finite arithmetic

Let \(a=3/2\) and \(M_2=\int(a^2+t^2)^{-2}\,d\mu(t)\). The Poisson identity and Euler formula give

\[
M_2=\frac29\left[
\frac{47}{12}-\zeta(2)-\frac23(\gamma_E+\log\pi)
-\sum_{m\ge2}
\frac{(1+\chi_4(m))\Lambda(m)(\log m+2/3)}{m^2}
\right].
\]

The elementary inequalities

\[
\zeta(2)>41/25,\qquad \gamma_E>57/100,\qquad\log\pi>57/50
\]

and the finite prime-power sum through 1000, bounded below by 221/200, give

\[
M_2<19/2700.
\]

Hence

\[
\mu([-3,3])<(45/4)^2(19/2700)=57/64<1.
\]

The left side is a nonnegative integer, so

\[
\boxed{\mu([-3,3])=0.}
\tag{32}
\]

The companion rational-arithmetic checker verifies the finite comparisons with exact fractions and explicit logarithm series bounds. This argument uses no external zero table.

### 6.2 Explicit positive-certificate contract

If

\[
P(x)\ge0\quad(0<x\le1/2),\qquad
f_P(t)\ge0\quad(|t|\ge3),
\]

and P is nonzero, (30) is strictly positive. Indeed, the prime powers 2^k have positive arithmetic weight, and a nonzero polynomial cannot vanish at all 2^{-k}.

Put

\[
S(P)=\sup_{|t|\ge3}(1+t^2)|f_P(t)|,\qquad
V(P)=\sup_{0<x\le1/2}\frac{|P(x)|}{x^2}.
\]

The elementary bounds

\[
\mu((1+t^2)^{-1})<8/5,
\qquad
\sum_{m\ge2}
(1+\chi_4(m))\Lambda(m)(\log m)^2m^{-2}<14
\]

give

\[
\boxed{
0<B_P-2P(1)\zeta(3)
\le\frac85 S(P)+14V(P).
}
\tag{33}
\]

Thus an integer polynomial family retaining P(1) nonzero and satisfying

\[
d_R^3\left(\frac85S(P_R)+14V(P_R)\right)\longrightarrow0
\tag{34}
\]

at suitable indices would prove irrationality.

The sign and norm conditions are finite rational polynomial inequalities in x in [0,1/2] and y=t^2>=9 after multiplication by positive denominators. This is a concrete algebraic search target, not an assertion that the required family has been found.

A working positivity instance is P=x^2-2x^3. It gives

\[
B_P-2P(1)\zeta(3)=2\zeta(3)-97/108>0.
\]

The numerator of f_P in y=t^2 becomes

\[
86016z^4+3006464z^3+35707392z^2+
154736640z+131526288
\]

after y=z+9, proving positivity on the whole allowed spectral region. Its size is approximately 1.506, so it is not an irrationality accelerator.

### 6.3 Exact finite-cutoff evaluation with moving kernels

Set \(b_r(X)=r-\sigma_X\) and

\[
f_{P,X}=\sum_r\alpha_rK_{b_r(X)}''.
\]

For X>=5 the widths are positive, and \(\sigma_X+b_r(X)=r\) exactly. Therefore the gamma evaluations stay at integer arguments even before the cutoff is taken to infinity.

If \(\mathcal P_{X,\Sigma}\) denotes the paired prime statistic evaluated on this integrable rational test, then

\[
B_P-2P(1)\zeta(3)
=
\mathcal P_{X,\Sigma}(f_{P,X})
+\sum_{m\le X}\lambda_m(\log m)^2P(1/m)
+\int_X^\infty(\log u)^2P(1/u)\,du.
\]

The error between the statistic and the exact spectral readout obeys

\[
\left|\mathcal P_{X,\Sigma}(f_{P,X})-\mu(f_P)\right|
\le
\frac{V(P)}X
\left[
2(\log X)^3+7(\log X)^2+14\log X+14
\right].
\tag{35}
\]

This is an absolute-convergence tail estimate, with no unknown PNT rate constant.

### 6.4 Principal-only denominator optimization

Using only the conductor-one character, evaluate at s=2r. Choose
\(\alpha_r=(2r-1)^3b_r\), integers b_r, and define

\[
Q(y)=\sum_{r=1}^N\alpha_ry^r,\qquad
f=\sum_{r=1}^N\alpha_rK_{2r-1/2}''.
\]

Then

\[
B-A\zeta(3)
=
4\mu_1(f)
+4\sum_{m\ge2}\Lambda(m)(\log m)^2Q(m^{-2}),
\]

where

\[
A=\sum_r\alpha_r,\qquad
B=\sum_r\alpha_rH_r^{(3)}+8\sum_rb_r.
\tag{36}
\]

The factor (2r-1)^3 absorbs the principal-pole denominator. Thus d_N^3 clears the arithmetic even though the evaluation points reach 2N. The prime positivity interval is [0,1/4].

## 7. A further failed shortcut was checked quantitatively

Consider forcing a long prime prefix to vanish by

\[
P(x)=x^a\prod_{\substack{2\le u\le Y\\u\text{ a prime power}}}(1-ux)^2,
\qquad a\ge2.
\]

Its prime remainder is genuinely small: terms through Y vanish, and every remaining term is bounded by the corresponding m^{-a} tail. With suitable degree allocation, the prime remainder after cubic clearing is as small as
\(\exp(-\tfrac12R\log R+O(R))\).

However, its exact archimedean linear form is

\[
L(P)=
\int_0^1P(x)(\log x)^2
\frac{1-x-x^2}{x^2(1-x)}\,dx.
\]

Writing \(\tau=(\sqrt5-1)/2\), the kernel is negative for x>tau. A direct estimate, uniform in the degree allocation, gives eventually

\[
L(P)\le-\frac{5P(1)}{2048R^2}.
\tag{37}
\]

So its actual signed readout, not just an upper norm bound, is too large after cubic clearing. Making the prime side negligible does not supply the required cancellation in the archimedean/spectral side.

Likewise, finite combinations of real shifted resolvent derivatives cannot annihilate the entire prime-power tail term by term: the powers of 2 and 3 give independent exponential-polynomial sequences. The compact-frequency tests of Section 2 evade that finite-shift restriction, which is why the restriction must not be advertised as a general impossibility theorem.

## 8. Revised proof spine and next mathematical target

The maximal justified architecture now is:

1. Full AHVR provides the actual spectral measures and Poisson identity.
2. Fourier support, optionally amplified by all characters of a prime modulus, removes the prime terms.
3. An explicit archimedean integral produces an exact rational linear form in zeta(3).
4. Coefficient factors absorb avoidable denominators; AHVRPNT supplies the remaining cofinal LCM budget.
5. A specific coefficient family must give nonzero signed readouts below that arithmetic budget.
6. The elementary integer-gap argument concludes irrationality.

Steps 1–4 and 6 have concrete mathematical adapters. Step 5 remains open for the proposed replacement families. The fixed-bandwidth absolute-norm shortcut is ruled out, and the positive prime-prefix square family is also ruled out.

This does not invalidate the earlier complete rational-function proof from AHVR's denominator bound. That route retains the Apéry rational partial fractions, telescoper, and Casoratian, with a bound of the form C*25^{-n}, combined with d_n^3<21^n cofinally. It remains the available complete mathematical spine. The new constructions identify exactly what would have to replace its accelerator to credit that additional truncation to AHVR itself.

The next B-Tier target should be a signed spectral cancellation theorem with exact primitive denominator accounting, or an arithmetic coefficient construction that makes the existing spectral bounds sufficient. A generic assertion that AHVR is stronger than PNT does not establish either statement.

## Sources and derivation provenance

The new filter identities, exact arithmetic normalizations, gap deduction, and obstructions in this report are worked derivations. The following primary sources supply their inputs and standard identities.

- AHVRPNT source revision 03d04eadf1a3f54943ee2020a54492f552deaab7:
  [AHVRPrimeIdentification.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeIdentification.lean),
  [AHVRPrimeArithmetic.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeArithmetic.lean),
  [AHVRPrimeBoundary.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeBoundary.lean),
  [AHVRPrimeTruncatedImport.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean).
- NIST DLMF:
  [digamma recurrence and duplication](https://dlmf.nist.gov/5.5);
  [polygamma special values and recurrence](https://dlmf.nist.gov/5.15).
- Mathlib primary documentation:
  [Dirichlet-character orthogonality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/DirichletCharacter/Orthogonality.html).
- Kalmykov, Nagy and Totik:
  [Asymptotically sharp Markov and Schur inequalities on general sets](https://arxiv.org/abs/1402.5288), equation (1) for the classical Markov bound.
- Zudilin:
  [An elementary proof of Apéry's theorem](https://www.math.ru.nl/~wzudilin/PS/apery.pdf), for the classical rational-function construction underlying the previously retained complete spine.

The companion exact-rational checker concerns the finite comparisons in the gap proof, the positive rational-filter example, and the degree-eight all-character arithmetic cancellation. It is not a Lean proof checker and does not establish an asymptotic accelerator.

