# How long can a Gaussian prime test keep passing?

**Research draft · 26 December 2026**

For each fixed number field, counts of degree-one primes give an exact formula for the supremal horizontal displacement of its nontrivial Dedekind zeta zeros. The formula uses only the longest consecutive run of a real inequality in a finite interval. The corresponding complex statistic also singles out a zero and its multiplicity whenever the growth rate is positive.

The starting point is [R08, §§66–67](https://github.com/randogelist/attack-on-stokes/blob/269e175f04ea20cd34f193b3fe25734124027f8c/DAI/Grand_RH_Residual_Cross_B-TIER.txt#L4479-L4638), which uses the quotient for a Galois field and its maximal abelian subfield. Here an explicit term removes the pole at one. This permits a direct statement for any fixed field, including a nonnormal field, without a Dirichlet GRH premise. Section 5 supplies an extra estimate for individual maximal runs.

## 1. A finite prime statistic

Let $K$ be a number field. For each rational prime $p$ unramified in $K$, let $a_K(p)$ be the number of prime ideals above $p$ of residue degree one. Set $a_K(p)=0$ at the excluded primes. For integers $j\ge4$, $n\ge3$, write

$$
 y=\log n,\quad v=y/j,\quad u=y-v/2,\quad \tau=1/j+y^{-1/3},
 \qquad z_s=s-1/2-i\tau,\quad P_y(s)=\exp(u z_s+v z_s^2).
$$

Define

$$
 S_j(n)=\sum_{p\le n^4}
 \frac{a_K(p)\log p}{p^{1/2+i\tau}\sqrt{4\pi v}}\,
 \exp\left(-\frac{(\log p-u)^2}{4v}\right)-P_y(1).
 \tag{1}
$$

The real test passes at $n$ if $|\Re S_j(n)|\le1$. Write $L_j(N)$ for the maximum number of consecutive passing integers inside $[N,\lfloor N\log N\rfloor]$, with value zero for an empty set of passes.

For each distinct nontrivial zero $\rho=1/2+b_\rho+i\gamma_\rho$ of $\zeta_K$ write $m_\rho$ for its multiplicity. Put

$$
 B_K=\sup_\rho |b_\rho|,\qquad
 R_j(\rho)=b_\rho+\frac{b_\rho^2-b_\rho/2-(\gamma_\rho-1/j)^2}{j},
 \qquad r_j=\max(0,\sup_\rho R_j(\rho)).
$$

**Theorem.** For every fixed $j\ge4$,

$$
 \lim_{n\to\infty}\frac{\log(1+|S_j(n)|)}{\log n}=r_j.
 \tag{2}
$$

For all sufficiently large fixed $j$,

$$
 \lim_{N\to\infty}\frac{\log(1+L_j(N))}{\log N}=1-r_j,
 \qquad
 B_K=1-\lim_{j\to\infty}\lim_{N\to\infty}
             \frac{\log(1+L_j(N))}{\log N}.
 \tag{3}
$$

The order of limits matters. These are identities for the displacement. A proof that the final iterated limit equals one for every field would require an additional arithmetic argument.

For $b_\rho\le0$ one has $R_j(\rho)\le0$, and for $b_\rho>0$ one has $R_j(\rho)\le b_\rho$. Each fixed zero satisfies $R_j(\rho)\to b_\rho$. Symmetry gives $r_j\to B_K$ even when the supremum is unattained. If $r_j>0$, the quadratic height penalty gives a finite nonempty set of maximizers and hence $r_j<1/2$.

## 2. Passing from primes to zeros

For each fixed $j$ one has, on the full integer tail,

$$
 S_j(n)=-\sum_\rho m_\rho P_y(\rho)+o(1).
 \tag{4}
$$

Here and below the implied constants may depend on $K,j$. We include details about the squares because their removal uses the oscillation in (1).

Let $W_y(t)=(4\pi v)^{-1/2}\exp(-(t-u)^2/(4v))$. The Mellin transform of $x^{-1/2-i\tau}W_y(\log x)$ on the positive half-line is $P_y(s)$. First take the complete sum with coefficients of $-\zeta_K'/\zeta_K$, including all prime powers. Mellin inversion on $\Re s=2$ and a shift to $\Re s=-1/2$ give the residue $P_y(1)$ and the negative zero sum in (4). At zero the exponent has real part at most $y(-1/2+1/(2j))$. On the left line the upper bound is $y(-1+3/(2j))-v(\Im s-\tau)^2$. Thus the residue at zero and the left integral are exponentially small.

For clarity, the standard fixed-field zero count gives $O_K(\log(2+|T|))$ zeros per unit of height. In each sufficiently high unit interval one can choose a height at distance $\gg_K1/\log(2+|T|)$ from every zero ordinate. The local partial-fraction expansion of the logarithmic derivative then bounds it by $O_K(\log^2(2+|T|))$ across the horizontal segment. The functional equation and absolute convergence at real part $3/2$ give the logarithmic bound on the left line. These estimates justify the shift and absolute convergence of the zero sum.

The terms of degree $k\ge3$ are bounded using $\sum_{p,k\ge3}(\log p)p^{-k/2}<\infty$ and tend to zero by dominated convergence. The finitely many bad Euler factors satisfy the same conclusion for all $k\ge1$. For the tail of first powers put $t=\log p\ge4y$. Majorization by integers in unit intervals reduces the exponent to

$$
 t/2-(t-u)^2/(4v).
$$

At $4y$ it is at most $-7y$ for $j\ge4$ and decreases with slope bounded away from zero. The cutoff therefore costs $O(e^{-6y})$.

In the normal closure take the permutation character $\psi$ on embeddings of $K$. At an unramified prime the coefficient of $\log p$ at $p^k$ is $\psi(\mathrm{Frob}_p^k)$, since cycles of length dividing $k$ contribute their lengths. Write $h(p)=\psi(\mathrm{Frob}_p^2)$ and let $\kappa$ be the average of $g\mapsto\psi(g^2)$ over the group. The fixed-field Chebotarev prime theorem gives

$$
 \sum_{p\le x}h(p)\log p=\kappa x+O_K(x\exp(-c_K\sqrt{\log x})).
$$

A possible fixed exceptional real zero is absorbed in this error for sufficiently large $x$. Partial summation with $t=2\log p$ gives the square contribution

$$
 \sum_p\frac{h(p)\log p}{p}\,W_y(2\log p)e^{-2i\tau\log p}
 =\frac{\kappa}{2}\int_{\mathbb{R}} W_y(t)e^{-i\tau t}\,dt+o(1)
 =\frac{\kappa}{2}e^{-i\tau u-v\tau^2}+o(1).
$$

In fact on $y/2\le t\le2y$ the integral of $W_y+|\partial_t W_y|+|\tau| W_y$ is bounded, so the error there is $O(\exp(-c'\sqrt y))$. The tails cost exponentially little by Gaussian decay and the elementary Chebyshev bound. Since $v\tau^2\to\infty$, the squares tend to zero. This proves (4).

## 3. The dominant zero and its multiplicity

The log modulus and phase of $P_y(\rho)$ are

$$
 H_\rho(y)=yR_j(\rho)+2(\gamma_\rho-1/j)y^{2/3}/j-y^{1/3}/j,
 \qquad
 \Phi_\rho(y)=(\gamma_\rho-1/j-y^{-1/3})y(1+(2b_\rho-1/2)/j).
$$

The set with $R_j(\rho)\ge0$ is finite. The sum over its complement is exponentially small for fixed $j$. For bounded heights this follows from a strict negative maximum on the discarded finite set, and for large heights from $H_\rho(y)\le-c_j y\gamma_\rho^2$ and the unit-height count. The same holds after one derivative in $y$, since differentiation introduces at most a polynomial in the height for $y\ge1$.

If $r_j=0$, the finite terms are at most $\exp(O(y^{2/3}))$, which proves (2) in this case. If all $b_\rho=0$, the conclusion improves to $S_j(n)\to0$. A zero with $\gamma_\rho=1/j$ has modulus $\exp(-y^{1/3}/j)$, and every other fixed zero decays exponentially.

Suppose $r_j>0$. Among the maximizers choose the one with greatest ordinate and denote it by $\rho_*$. It is a unique location because $R_j$ increases strictly with $b$ at fixed ordinate throughout the strip. Every other maximizer loses at least a positive multiple of $y^{2/3}$ in the exponent. The other retained terms lose a positive multiple of $y$. Consequently

$$
 S_j(n)=-m_* P_y(\rho_*)+o(\exp(H_*(y))).
 \tag{5}
$$

This proves (2). It also gives further information from moduli alone. In the case $r_j>0$ the statistic is eventually nonzero and

$$
 \gamma_*=\frac1j+\frac j2\lim_{n\to\infty}
      \frac{\log|S_j(n)|-r_j y}{y^{2/3}},
 \qquad
 m_*=\lim_{n\to\infty}|S_j(n)|e^{-H_*(y)}.
$$

Solving $R_j(\rho_*)=r_j$ at this ordinate recovers $b_*$ by strict monotonicity. The recovered multiplicity belongs to this selected location. Other zero locations need not be selected by any $j$.

## 4. Real runs

On the critical-line law all late integers pass, which proves (3) in that case. Otherwise $r_j>0$ for every sufficiently large $j$. Fix such a $j$ large enough also that $1/j$ is no zero ordinate. Local finiteness near height zero permits this choice, even if a real zero occurs.

Keep the finite real comparison function

$$
 D(y)=-\Re\sum_{R_j(\rho)\ge0}m_\rho P_y(\rho)
     =e^{H_*(y)} f(y),\qquad f(y)=-m_*\cos\Phi_*(y)+e(y).
$$

By the finite gaps above, $e(y),e'(y)\to0$. Also $H_*'(y)\to r_j$, and $\Phi_*'(y)$ tends to a nonzero constant. The values $\Re S_j(n)$ equal $D(\log n)+o(1)$.

Take a phase interval of radius $\pi/6$ around each sufficiently late zero of the cosine. On its inverse image the derivative $f'$ has constant sign and absolute value bounded above and below by positive constants. The endpoint signs are opposite, giving a unique root $y_\ell$ of $f$. Outside these intervals $|f|$ stays bounded below. Adjacent roots are separated by distances bounded above and below by positive constants. The variation of $H_*$ on each interval is bounded.

The mean value theorem now gives constants $0<c<C$ with the following properties for all late samples.

- Every integer satisfying $|\log n-y_\ell|\le c e^{-H_*(y_\ell)}$ passes.
- Every passing integer satisfies $|\log n-y_\ell|\le C e^{-H_*(y_\ell)}$ for some $\ell$.

Use thresholds $1/2$ and $3/2$ on $|D|$ to absorb the error. In integer coordinates the inner and outer intervals have lengths comparable to

$$
 x_\ell e^{-H_*(y_\ell)}=x_\ell^{1-r_j+o(1)},\qquad x_\ell=e^{y_\ell}.
$$

These lengths diverge. Different outer intervals have gaps $\gg_{K,j}x_\ell$. Every sufficiently large $[N,C_{K,j}N]$ contains an entire inner interval for a suitable constant $C_{K,j}$. Any run in $[N,N\log N]$ lies in one outer interval, and for every such interval meeting this range $\log x_\ell/\log N\to1$ uniformly. These two bounds prove (3). They suffice even without knowing the behavior at the edges of each outer interval.

## 5. Why each outer interval contains only one run

A value error tending to zero could in principle split off extra passes near the boundary. The following increment estimate rules this out. It also supplies the additional detail needed for the individual-run assertion in R08 §67.

Write $T(y)$ for the continuous first-power sum in (1) with the cutoff removed, still subtracting $P_y(1)$. For real $y$ sufficiently large,

$$
 \left|\frac{d}{dy}\big(\Re T(y)-D(y)\big)\right|\ll_{K,j}1+y.
 \tag{6}
$$

To see this, differentiate the shifted complete-sum identity before removing powers. On the left contour the extra factor is $O_j(1+|\Im s|^2)$ and the Gaussian still gives exponential decay. The residue at zero and the discarded zero sum have the same decay by Section 3. For the powers to be removed, direct differentiation gives, at fixed $t\ge0$ and $y\ge1$,

$$
 |\partial_y(W_y(t)e^{-i\tau t})|
       \ll_j (1+t/y)^2 W_y(t).
$$

Local uniform summability follows from the Gaussian in $t$. For $k\ge3$ one may also sum $(1+k\log p)^2(\log p)p^{-k/2}$ absolutely, and the finitely many bad factors cause no problem. For squares the remaining bound is a constant times

$$
 \sum_{p}\frac{\log p}{p}(1+2\log p/y)^2 W_y(2\log p).
$$

Even replacing primes by all integers gives $O_j(1+y)$. In each bin $h\le 2\log p<h+1$ the sum of $(\log p)/p$ over integers is $O(1+h)$. Summing these bounds against the supremum of the weighted Gaussian in each bin gives the claim, since the width is $O_j(\sqrt y)$ and the height $O_j(y^{-1/2})$. This proves (6) without differentiating an unspecified error term in the prime number theorem.

The omitted first-power tail is $O(n^{-6})$ at integer arguments. Thus the change in $\Re S_j(n)-D(\log n)$ between adjacent samples is $O_{K,j}((1+\log n)/n)$. On a whole outer interval $D'=e^{H_*}(f'+H_*'f)$ has constant sign and magnitude $\gg_{K,j}e^{H_*(y_\ell)}$, since $f=O(e^{-H_*(y_\ell)})$ there. Its consecutive increments dominate the error increments. Hence $\Re S_j(n)$ is strictly monotone within each late outer interval. The passing integers there form one nonempty run, and its length is comparable to $x_\ell e^{-H_*(y_\ell)}$ before clipping.

For the quotient used in R08, subtract the corresponding formulas for the two fields and omit their common finite set of bad primes. The pole terms cancel. The same estimate holds after collecting coincident zero terms with their signed multiplicities and discarding zero coefficients. For the abelian replacement the additional line-law terms obey the same derivative estimates under its stated hypothesis.

## 6. Two exact tests

For this fixed field each of the following is equivalent to all of its nontrivial Dedekind zeta zeros lying on the critical line.

1. For arbitrarily large fixed integers $j$, arbitrarily large $n$ satisfy $|S_j(n)|\le1$.
2. For arbitrarily large fixed integers $j$, arbitrarily large $n$ pass the real test at both $n$ and $n+\lfloor n/\log n\rfloor$.

On the line law both follow from convergence to zero. Under failure, (5) excludes the first test for every sufficiently large fixed $j$. For the second, two such samples are too far apart for one outer interval and too close for different outer intervals. The same proof works with any positive integer separation $h(n)=o(n)$ satisfying $\log h(n)/\log n\to1$.

**Scope.** The proof is at the paper stage. Standard inputs are the functional equation, zero count and logarithmic derivative estimates for a fixed Dedekind zeta function, and fixed-field effective Chebotarev, for example Lagarias and Odlyzko, *Effective versions of the Chebotarev density theorem* (1977). The tests require exact or suitably error-controlled arithmetic when the pole subtraction is large. Neither the tests nor (3) prove the required passing property for all fields.
