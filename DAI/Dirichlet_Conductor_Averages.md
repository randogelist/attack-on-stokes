# Prime averages at exact Dirichlet conductor

**Research draft · 26 December 2026**

A finite real sum over primes in residue class one, followed by Möbius inversion in the modulus, isolates a single primitive conductor. A one-sided bound on its ordinary averages is equivalent to the critical-line statement at that conductor. When the bound holds, twisting those same averages recovers the total multiplicity at any fixed ordinate with error $O(1/N)$. A growing finite table also tests all conductors above one without assuming the Riemann hypothesis for zeta.

## 1. The recurrence and the tests

For an integer $n\ge2$ start with $W_0(n)=1$, $W_1(n)=4\log n$. For $k\ge1$ put

$$
 (k+1)W_{k+1}(n)=(4\log n-2k)W_k(n)-(k-1)W_{k-1}(n).
$$

For $d\ge1$ form the finite prime sum

$$
 A_d(k)=\varphi(d)\!\!\sum_{\substack{p\le16^k\\p\equiv1\bmod d}}
       \frac{\log p}{p^{5/2}}W_k(p),\qquad
 M_k=\frac{16}{9}\left(\frac53\right)^{k-1}\quad(k\ge1).
$$

The sum at $d=1$ runs over every prime through the cutoff. Let $h_q$ count primitive real characters of conductor exactly $q$, including the trivial character at $q=1$. It can be computed without character values by Möbius inversion of the number of roots of $x^2=1$ in the unit group modulo $d$. Indeed a finite abelian group and its dual have the same number of elements of order dividing two, and each character has a unique primitive inducer. Define

$$
 \boxed{D_q(k)=\mathbf1_{q=1}M_k-\sum_{d\mid q}\mu(q/d)A_d(k)-\frac{h_q}2.}
 \tag{1}
$$

For example $D_3(k)=A_1(k)-A_3(k)-1/2$. This subtracts the contributions from conductor one at each index, before any averaging or maximization. For $q=2$ there are no primitive characters and finite omitted Euler factors can still contribute to (1).

Write $H_q$ for the assertion that every nontrivial zero of every primitive character of conductor exactly $q$ is on the critical line. Let $m_q(t)$ be the sum of their multiplicities at $1/2+it$, and $\lambda(t)=(2+it)/(2-it)$.

**Theorem 1.** For every fixed $q$,

$$
 \boxed{H_q\ \Longleftrightarrow\
 \limsup_{N\to\infty}\frac1N\sum_{k=1}^N D_q(k)<+\infty.}
 \tag{2}
$$

When these equivalent conditions hold, for every fixed real $t$ one has

$$
 \boxed{\frac1N\sum_{k=1}^N D_q(k)\lambda(t)^{-k}
        =\frac{4m_q(t)}{4+t^2}+O_{q,t}(N^{-1}).}
 \tag{3}
$$

In particular the ordinary averages tend to the central multiplicity. There is no uniformity as the prescribed height approaches another zero ordinate.

**Theorem 2.** Let $Z_q$ be the multiset of nontrivial zeros of the primitive characters of conductor exactly $q$, and set

$$
 u_\rho=\frac{3/2+\rho}{5/2-\rho},\qquad
 R_q=\sup(\{1\}\cup\{|u_\rho|:\rho\in Z_q\}).
$$

Choose $q_0=1$ or $2$ and let

$$
 T_N=\max\big(\{1\}\cup\{D_q(k):q_0\le q\le\lfloor\sqrt N\rfloor,\ 1\le k\le N\}\big).
$$

Then unconditionally

$$
 \lim_{N\to\infty}T_N^{1/N}=\sup_{q\ge q_0}R_q.
 \tag{4}
$$

Moreover all $H_q$ for $q\ge q_0$ hold if and only if $T_N\le N$ at arbitrarily large $N$, equivalently at every sufficiently large $N$. With $q_0=2$ this formulation removes the zeta zeros even if they lie off the line. With $q_0=1$ it includes classical RH and is equivalent to Dirichlet GRH, since omitted finite Euler factors of induced characters have zeros only on $\Re s=0$.

## 2. An expansion for one character

For a character $\chi$ modulo $d$, possibly imprimitive, write $\delta_\chi$ for its principal indicator and $L_\chi$ for its $L$-function. Put

$$
 D_\chi(k)=\delta_\chi M_k-
 \sum_{p\le16^k}\chi(p)\frac{\log p}{p^{5/2}}W_k(p)
 -\tfrac12\delta_{\chi^2}.
$$

Orthogonality gives $D_q(k)=\sum_{d\mid q}\mu(q/d)\sum_{\chi\bmod d}D_\chi(k)$. This uses the pole term at one exactly once for each modulus before inversion. Square poles explain the last constant.

Use $s(z)=5/2-4z/(1+z)$. The weights are the Taylor coefficients of

$$
 H_n(z)=\exp(4(\log n)z/(1+z)).
$$

Differentiating gives the recurrence. On $|z|=r<1$, $\Re(z/(1+z))\le r/(1+r)$. Cauchy's bound at $r=1/3$ gives $|W_k(n)|\le3^kn$. Letting $r$ increase to one also gives $|W_k(n)|\le n^2$. Therefore replacing the prime cutoff by the full coefficient costs $O((k+1)(3/4)^k)$ per character, summable in $k$.

Write $B_\chi(s)=-L_\chi'(s)/L_\chi(s)$. Absolute convergence near $s=5/2$ gives the identity

$$
 \sum_p\chi(p)(\log p)p^{-s}
 =B_\chi(s)-B_{\chi^2}(2s)
 -\sum_p\sum_{\substack{r\ge3\\r\ {\rm odd}}}\chi(p)^r(\log p)p^{-rs}.
 \tag{5}
$$

The second term evaluates a logarithmic derivative at $2s$ without a chain-rule factor. The coefficient from each odd power uses $W_k(p^r)$, so their total is absolutely bounded by $\sum_{p}\sum_{r\ge3}(\log p)p^{-r/2}<\infty$.

For an entire order-one function with the zeros considered here, the genus-one product gives for $k\ge1$

$$
 [z^k]\frac{F'}{F}(s(z))=
 \sum_{F(\rho)=0}\frac{4}{(5/2-\rho)^2}u_\rho^{k-1},
 \tag{6}
$$

counting multiplicities. Indeed $1/(s(z)-\rho)=(1+z)/((5/2-\rho)-(3/2+\rho)z)$, and constant regularizers do not enter positive coefficients. A zero at zero is included directly. Normal convergence near the expansion center follows from the summability of the inverse squared distances.

For $B_\chi$ remove the principal pole by using $(s-1)^{\delta_\chi}L_\chi(s)$. The pole contributes $\delta_\chi M_k$. For $B_{\chi^2}(2s)$ apply (6) to $(2s-1)^{\delta_{\chi^2}}L_{\chi^2}(2s)$ and multiply its logarithmic derivative by $-1/2$. The separate pole contributes $\delta_{\chi^2}/2$ for every $k\ge1$ since $1/(2s(z)-1)=(1+z)/(4(1-z))$. Its sign in $D_\chi$ before centering is positive. Every zero in the scaled term has real part strictly below $1/2$ by nonvanishing on $\Re s=1$. Trivial zeros and missing local factors also lie strictly to the left of the critical line.

For a strip zero define $w_\rho=\rho-1/2$ and $b_\rho=4/(4-w_\rho^2)$. The contribution of (6) is $b_\rho u_\rho^k$. One has

$$
 |u_\rho|^2=1+\frac{8(\Re\rho-1/2)}{|5/2-\rho|^2},
 \qquad \Re b_\rho>0 .
$$

All strip zeros of an induced character equal those of its primitive inducer with multiplicity. Möbius inversion cancels the multiplicity of each inducer of conductor $f\mid q$ by $\sum_{f\mid d\mid q}\mu(q/d)=\mathbf1_{f=q}$. Consequently

$$
 D_q(k)=\sum_{\rho\in Z_q} b_\rho u_\rho^k+E_q(k),
 \qquad |E_q(k)|\ll q\log(2q).
 \tag{7}
$$

Here and below the notation $\rho\in Z_q$ repeats each occurrence. The sum is real by conjugation of the character family.

## 3. Uniform control and bounded twisted remainders

We justify the bound in (7) and the stronger fact that for any fixed $q$ and real $t$,

$$
 \sup_N\left|\sum_{k\le N}E_q(k)\lambda(t)^{-k}\right|<\infty .
 \tag{8}
$$

For a primitive inducer of conductor $f\mid d$, the classical unit-height zero count is $O(\log(2f(2+|T|)))$ at height $T$, uniformly in $f$. Summing against $(1+T^2)^{-1}$ bounds the inverse-square coefficient mass by $O(\log(2d))$ per character. This applies to the scaled zeros as well. Trivial zeros contribute $O(1)$. Each deleted Euler factor at $p\mid d$ has its zeros on the imaginary axis at spacing $2\pi/\log p$, with total inverse-square weight $O(1+\log p)$. Their sum is $O(\log(2d))$. For each of these error terms the multiplier has modulus at most one. The odd powers and the cutoff error were estimated in Section 2. Summing over characters and then over divisors uses $\sum_{d\mid q}\varphi(d)=q$. This proves (7) and also $\sum_{\rho\in Z_q}|b_\rho|\ll q\log(2q)$.

For (8) fix $\lambda=\lambda(t)$, so $|\lambda|=1$ and $\lambda\ne-1$. The multipliers from the non-strip errors in (6) have modulus strictly less than one and their only possible accumulation point is $-1$. Thus they stay a positive distance from $\lambda$ for fixed $q,t$. The twisted geometric sums are uniformly bounded, and the coefficient masses are summable.

For the odd powers one needs cancellation in $k$. The identity

$$
 \sum_{k=0}^N W_k(n)\lambda^{-k}
 =\lambda^{-N}[z^N]\frac{H_n(z)}{1-\lambda z}
$$

shows that the left side is $O_t(n^2(1+\log n))$, uniformly in $N$. To see this, split the numerator into $H_n(\lambda^{-1})$ and $H_n(z)-H_n(\lambda^{-1})$. The first term contributes at most $n^2$. The other quotient is bounded throughout the disk by the stated bound. Near $\lambda^{-1}$ use $H_n'(z)=4(\log n)H_n(z)/(1+z)^2$ along a line segment away from $-1$. Elsewhere use $|H_n|\le n^2$. Cauchy's estimate with radius tending to one now applies. Since

$$
 \sum_{p}\sum_{r\ge3}(\log p)p^{-r/2}(1+r\log p)<\infty ,
$$

this also proves the bounded partial sum claim for the odd powers. The cutoff errors are absolutely summable. This finishes (8).

## 4. The ordinary average and the twisted averages

If $H_q$ holds, all $u_\rho$ have modulus one. The multiplier equals $\lambda(t)$ exactly at $\rho=1/2+it$, where $b_\rho=4/(4+t^2)$. The other multipliers stay a positive distance from this fixed point by discreteness of the zeros and accumulation only at $-1$. Their geometric sums are bounded. Equation (8) gives (3), including $t=0$.

For the converse an unconditional identity is useful. For fixed $q,t$, summing (7) as a geometric series yields

$$
 \sum_{k=1}^N D_q(k)\lambda^{-k}
 =\frac{4N m_q(t)}{4+t^2}+
   \sum_{\substack{\rho\in Z_q\\\Re\rho>1/2}}
   b_\rho\frac{u_\rho}{u_\rho-\lambda}
           \left(\frac{u_\rho}{\lambda}\right)^N+O_{q,t}(1).
 \tag{9}
$$

For the terms on the left of the line and the nonresonant terms on it, boundedness follows as before. In the right-hand sum the constant endpoints from geometric summation are bounded in aggregate, since these multipliers too stay away from $\lambda$. At $t=0$ the right-hand coefficient has strictly positive real part, as

$$
 b_\rho\frac{u_\rho}{u_\rho-1}
 =\frac1{w_\rho}+\frac1{2-w_\rho},
 \qquad 0<\Re w_\rho<1/2 .
$$

Suppose $H_q$ fails. Reflection gives $R_q>1$. The maximum $R_q$ is attained at finitely many distinct locations, since $|u_\rho|\to1$ at large heights. The remaining contributions in (9) are $O_q(r^N)$ for some $1<r<R_q$. On the maximizing set the phases $u_\rho/R_q$ return simultaneously to any prescribed neighborhood of one with bounded gaps in the exponent. Indeed let $v$ be the vector of phases and take the compact closure of its integer powers. Finitely many translates $v^a U$ of an identity neighborhood $U$ cover the closure, say with $|a|\le H$. Applying the cover to $v^{N-H}$ gives a return exponent in $[N-2H,N]$.

At these returns the leading real sum in (9) at $t=0$ is at least a positive constant times $R_q^N$, where $N$ here denotes the return exponent. The ordinary average thus has limsup $+\infty$. This proves (2). For each individual primitive character the same proof applies to $\Re D_\chi$ in (2), and to the complex $D_\chi$ in (3) with its own multiplicity. Indeed any coincidences reinforce the positive real parts, and the functional equation with conjugation gives reflection for that character.

## 5. All conductors in one table

Apply the same return argument to (7), this time with coefficients $b_\rho$. For each fixed $q$ it gives

$$
 \max(1,\max_{k\le N}D_q(k))\asymp_q R_q^N .
$$

For $R_q=1$ this follows directly from (7). For $R_q>1$ the bounded backward gap from $N$ costs only a fixed factor. This proves the lower limit in (4) by holding any one $q\ge q_0$ fixed. The uniform estimates in Section 3 give, with $R=\sup_{q\ge q_0}R_q\le5/3$,

$$
 T_N\ll \sqrt N\log(2N) R^N.
$$

This proves the upper limit. If all relevant zeros are on the line, $R=1$ and the bound is $o(N)$. If one conductor fails, its record forces $T_N>N$ at every sufficiently large cutoff. No explicit first cutoff follows.

## Scope and comparison

The branch's record comparison used the class-one sums at $Q$ and at $1$ separately and assumed RH to control the baseline. Formula (1) is a different statistic with an exact-conductor interpretation. The primitive conductor statements obtained for $q>1$ are criteria. Classical RH alone has not been shown to imply their hypotheses. The test uses finite real sums of exponential length, and no certified numerical decision algorithm is claimed.

The classical analytic inputs are the Dirichlet Euler products, continuation and functional equations, nonvanishing on the line of real part one, the genus-one factorization and the conductor-uniform local zero count. See Davenport, *Multiplicative Number Theory*, and Iwaniec and Kowalski, *Analytic Number Theory*. Comparisons with generalized Li criteria and prime formulas for zeros would be needed for a priority assessment. This draft has no new Lean verification.
