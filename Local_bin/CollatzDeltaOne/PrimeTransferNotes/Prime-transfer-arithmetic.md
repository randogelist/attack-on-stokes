# Two sharper arithmetic tests for Collatz density one

**Paper deductions · 30 December 2026 · Companion to Prime Transfer, revision 4 · No new Lean certification**

The [B-Tier input summary](Inputs.md) asks whether the natural density $\delta_1$ of positive integers reaching 1 equals one. Put $b=1-\delta_1$. Under the paper inputs specified below, two improvements are available.

* For exactly the sample in (P16), the coefficient multiplying $b$ in the lower bound rises from $3/20$ to $2\log(17/8)=1.5075436047\ldots$. The new coefficient is optimal within the nonnegative one-prime penalty method described in section 2.
* The critical moment in (P11) and (P24) diverges under the additional discrepancy estimate (P25) at infinite time. At $rb=1$ the integral is at least a constant times $\log(1/h)$.

Both results allow $0<b<1$. Neither one proves WX02. The [checked density result](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/main.lean#L68-L73) gives $\delta_1>0$. No knowledge of the numerical size of that positive lower bound is needed here.

## 1. The same three-factor sample

Use natural logarithms except in the clock. Let $\tau(n)$ be ordinary first hitting time of 1, with value $\infty$ for failure. Write $d(n)=\mathbf1_{\tau(n)>8\lceil\log_2 n\rceil}$. For $X=2^m$ put $a=4/25$, $z=X^a$. Let $L_3(X)$ count the squarefree $n\in[X,2X)$ with $d(n)=1$, all prime divisors at least $z$, and at most three prime factors. Define $A_m=(\log X)L_3(X)/X$.

**Claim under §§6, 9 and the sieve input of §10.** Use the late density from AX1 and the proof of (P15), including the paper meeting estimate AX2. Then

$$
2\log(17/8)\,b\ \le\ \liminf_m A_m\ \le\ \limsup_m A_m\ \le\
4\left(1+\int_2^{17/8}\frac{\log(u-1)}{u}\,du\right)b.
\tag{1}
$$

The upper coefficient is below $4.015625$ by $\log(u-1)\le u-2$ and $1/u\le1/2$. The original upper coefficient was $25/6$.

### Approach the half-level from below

Fix $12/25<\theta<1/2$ and take $D=X^\theta$. The proof of (P15) works unchanged for this fixed exponent. In its notation, the boundary term $WD$ and the exceptional-residue error $2^tD$ are $o(X/\log X)$ since $W$ is polylogarithmic and $2^t\le X^{1/4}$. In the large-sieve step for $Q\le P\le D$,

$$
\min(P^2,X/P^2)\ \ge\ \min(Q^2,X^{1-2\theta})=Q^2
$$

for sufficiently large $X$. Thus the same dyadic $M$, group count and error summation apply. We first take $m\to\infty$ with fixed $\theta$, and only then let $\theta$ rise to $1/2$. No assertion at the half-level itself is required.

The common deadline $8(m+1)$ differs from the individual one only at $X$. Use the common deadline throughout the weighted argument. Correcting the final unweighted count costs at most one.

### Sieve terms

With $s=\theta/a$ we have $3<s<25/8$. Use the linear sieve weights from §10 with the usual functions from [Kevin Ford, The linear sieve, equation (7.3) and following formula](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf). In this range

$$
s f(s)=2e^\gamma\log(s-1),\qquad
s F(s)=2e^\gamma\left(1+\int_2^{s-1}\frac{\log(u-1)}u\,du\right).
$$

The second identity follows by integrating $(sF(s))'=f(s-1)$ from 3. As in §10 apply (P15) to the nonnegative upper sieve and the difference of upper and lower sieves. For the normalized late count with all factors at least $z$, the resulting lower coefficient of $b$ is $(2/\theta)\log((\theta-a)/a)$. The upper coefficient is $(2/\theta)(1+\int_2^{s-1}\log(u-1)\,du/u)$. The latter gives (1) on dropping the squarefree and factor-count restrictions and passing to the limit.

Set $v=17/50$, $y=X^v$. Choose a fixed $0<\lambda<4-1/v$ and use the weight

$$
w(n)=\lambda-\sum_{\substack{p\mid n\\z\le p<y}}
       \left(1-\frac{\log p}{v\log X}\right).
$$

On a squarefree rough integer with at least four prime factors the sum is at least $4-\log(2X)/(v\log X)>\lambda$ eventually. Elsewhere $w(n)\le\lambda$. Nonsquarefree rough integers cost $O(X/z+\sqrt X)$ in the upper comparison by summing $p^2\mid n$ over $p\ge z$.

For each prime in the subtraction use the upper sieve with level $D/p$ and cutoff

$$
z_p=\min\{z,(D/p)^{1/2}\}.
$$

This minimum matters when $\theta>12/25$. Its sieve parameter lies between $2$ and $17/8$, so its mean is at most $(2+o(1))/\log(D/p)$ uniformly. The sieve covers every rough multiple of $p$. Each divisor in the combined weight has exactly one prime at least $z$, namely $p$. Thus the combined coefficients are bounded by one, squarefree and supported through $D$. The combined weight is nonnegative and has mean $O(1/\log X)$. This justifies using (P15) once for the full subtraction.

By prime partial summation the subtracted normalized term is at most $(2/\theta)bJ_\theta+o(1)$, where

$$
J_\theta=\int_a^v\frac{1-t/v}{t(1-t/\theta)}\,dt
=\log(v/a)+(\theta/v-1)\log\frac{\theta-v}{\theta-a}.
$$

Consequently

$$
\liminf_m A_m\ge\frac{2b}{\theta}
\left(\log\frac{\theta-a}{a}-\frac{J_\theta}{\lambda}\right).
$$

Take $\lambda\uparrow4-1/v$ and $\theta\uparrow1/2$. Since $a+v=1/2$, we have $J_{1/2}=(2-1/(2v))\log(v/a)$. The ratio $J_{1/2}/(4-1/v)$ equals $\tfrac12\log(v/a)$, and $v/a=17/8$. This proves (1).

## 2. Why the cutoff is optimal for this method

Consider separable penalties $g(t)\ge0$ on individual prime exponents $t=\log p/\log X$. Normalize the weight to $1-\sum g(t)$. Require $\sum_{i=1}^4g(t_i)\ge1$ for every $t_i\ge a$ with sum 1. This is the continuous four-factor constraint used to reject all unwanted configurations. The limiting upper-sieve charge on $[a,v]$ is proportional to

$$
\int_a^v g(t)\,d\nu(t),\qquad d\nu(t)=\frac{dt}{t(1-2t)}.
$$

The tuple $(t,t,1/2-t,1/2-t)$ imposes $g(t)+g(1/2-t)\ge1/2$. The measure is symmetric under this reflection. Hence

$$
\int_a^v g(t)\,d\nu(t)\ge\frac14\nu([a,v])=\frac12\log(v/a).
$$

The limiting penalty $g(t)=\max(v-t,0)/(4v-1)$ has equality for every reflected pair. It vanishes above $v$. The strict finite-$X$ version in section 1 approaches this optimum. The argument gives no optimality claim for joint penalties on pairs of prime factors or other sieves.

At precision $j$ in §3 of Prime Transfer, a sufficient test now is $\liminf A_m\le 2\log(17/8)\,e_j$, with $e_j=(4.45\cdot10^{-15})^{j+1}$. A vanishing liminf still forces $\delta_1=1$. The improvement raises the allowable error in this test by a factor of about 10.05. It supplies no estimate of the observed liminf.

## 3. The critical moment of the indexed Euler product

Let $p_n$ denote the $n$th prime, and set

$$
Z(s)=\prod_{n:\,d(n)=1}(1-p_n^{-s})^{-1},\qquad
I_r(T)=\sup_{0<h\le1}\int_{-T}^T|Z(1+h+it)|^r\,dt.
$$

Here the trajectory starts at the index $n$. Sections 6–7 of Prime Transfer give finiteness for $rb<1$ and divergence for $rb>1$. Add the paper estimate (P25) at $T=\infty$ from §17, along with existence of $\delta_1$. For fixed $r,T>0$ these inputs give

$$
I_r(T)<\infty\quad\Longleftrightarrow\quad rb<1.
\tag{2}
$$

When $rb=1$, the integral at $h$ is $\gg_{r,T}\log(1/h)$ as $h\downarrow0$. This proof uses a property of the Collatz failure set in addition to the density statement. A generic density asymptotic alone would leave the critical case open.

### The harmonic discrepancy of genuine failures

Write $F(n)=\mathbf1_{\tau(n)=\infty}$ and $N(Y)=\sum_{n\le Y}F(n)$. Then $F(n)\le d(n)$. At infinite time, (P25) transfers from successes to failures since the unrestricted residue discrepancy is $O(1)$. Even inputs map to $n/2$, and odd inputs map bijectively to $y=(3n+1)/2\equiv2\pmod3$. Eventual failure is unchanged. Therefore

$$
N(Y)=N(Y/2)+\tfrac13 N(3Y/2)+O(Y/(\log Y)^4).
$$

Endpoint rounding costs $O(1)$. Put $G(x)=e^{-x}N(e^x)-b$, $A=\log2$, $C=\log(3/2)$. We know $G(x)\to0$ and $A>C$. The recurrence gives

$$
2G(x)-G(x-A)-G(x+C)=O(x^{-4}).
$$

Integrate from $x$ to $R$ and let $R\to\infty$. Only boundary intervals survive, and the two at $R$ tend to zero. Up to an overall sign, this gives

$$
K(x)=\int_{x-A}^xG(u)\,du-\int_x^{x+C}G(u)\,du=O(x^{-3}).
$$

In particular $K$ is integrable near infinity. Fix $x_0>A$ sufficiently large. Integrating once more and exchanging the two finite integrals gives

$$
\int_{x_0}^R K(x)\,dx
=(A-C)\int_{x_0}^R G(x)\,dx+C_{x_0}+o(1).
$$

Indeed the two end corrections at $R$ are bounded by $(A^2+C^2)\sup_{[R-A,R+C]}|G|$. Since $A-C=\log(4/3)>0$, the improper integral of $G$ converges. Partial summation now gives convergence of

$$
\sum_{n\ge1}\frac{F(n)-b}{n}.
$$

The discrepancy in the partial summation formula is $N(Y)-b\lfloor Y\rfloor=Y G(\log Y)+O(1)$, so the boundary term tends to zero and the remaining integral differs from the integral of $G$ by an absolutely convergent term.

### A lower bound without a slowly varying loss

For $n\ge3$ use $1/p_n=1/(n\log n)+O(\log\log n/(n\log^2 n))$, for example from [Axler, New estimates for the nth prime number, equations (1.10)–(1.11)](https://arxiv.org/pdf/1706.03651#page=2). The error is summable. Partial summation with $1/\log n$ proves convergence of $\sum_n(F(n)-b)/p_n$. Its Abel sums with factors $p_n^{-h}$ stay bounded as $h\downarrow0$. Thus

$$
\log Z(1+h)\ \ge\ \sum_n F(n)p_n^{-1-h}
=b\sum_p p^{-1-h}+O(1)=b\log(1/h)+O(1).
$$

The last step follows from the pole of $\zeta$ and bounded higher prime powers in $\log\zeta$. In particular $Z(1+h)\gg h^{-b}$. Late starts which eventually succeed can only increase the left side.

### Detecting the endpoint with a positive kernel

Take $rb=1$, put $\alpha=r/2$, and let $c_\alpha(n)\ge0$ be the coefficients of $Z^\alpha$ in §7. Use the branch from the absolutely convergent logarithm in $\Re s>1$. For $j\ge0$ put

$$
S_j(h)=\sum_{e^j\le n<e^{j+1}}c_\alpha(n)n^{-1-h}.
$$

Set $U=\min(T,1)$. The triangular weight $\max(1-|t|/U,0)$ has Fourier integral $U(\sin(Ux/2)/(Ux/2))^2$ at frequency $x$. This is nonnegative everywhere and at least a positive multiple of $U$ on $|x|\le1$. Expand $|Z^\alpha|^2$ against that weight, retaining only terms from a common shell. Absolute convergence at every $h>0$ justifies the expansion. We get

$$
\int_{-T}^T|Z(1+h+it)|^r\,dt\gg_T\sum_{j\ge0} S_j(h)^2.
$$

For each dyadic $u=2^{-\ell}$ between $h$ and a small fixed $u_0<1/2$, use the vector $v_u(j)=\sqrt u\,e^{-uj}$. Since $\alpha b=1/2$,

$$
\langle S(h),v_u\rangle\ge\sqrt u\,Z(1+h+u)^\alpha
\gg\sqrt{u/(h+u)}\gg1.
$$

For $w=2^{-k}$ in the same list, $\langle v_u,v_w\rangle=\sqrt{uw}/(1-e^{-u-w})\ll2^{-|\ell-k|/2}$. With $L$ scales the squared norm of their sum is therefore $O(L)$. Cauchy–Schwarz against this sum gives $\sum_j S_j(h)^2\gg L\asymp\log(1/h)$. This proves critical divergence. The bounded factor in (P24) gives the same conclusion for $Z_R$ under (P23).

## 4. What would actually imply density one

The two-prime test in (P37) can be combined with the shell count in (P38) without a numerical lower bound for $\delta_1$. On the specified prime-root lists define $u_q$ as the fraction of $p$ with late product $pq$ and $J_m=\mathbb E_q u_q(1-u_q)$. Let $B_m=(\log X_m/X_m)\sum_{X_m\le n<2X_m,\,n\in S}d(n)$ use **the semiprime family of §21** at any dyadic $X_m\to\infty$. On the paper inputs for (P35) and (P38),

$$
J_m\to b(1-b),\qquad B_m\to b,\qquad
B_m-J_m\to b^2=(1-\delta_1)^2.
$$

Hence a proof of $\liminf(B_m-J_m)\le0$ would suffice. At precision $j$ the weaker inequality $\liminf(B_m-J_m)\le e_j^2$ would give $b\le e_j$. A single finite computation cannot establish either asymptotic assertion.

The B-Tier note labels the vanishing problem WX02. Its transfer formulas specify how a deficit would appear in the sampled counts. They allow a positive deficit. These arguments also leave the separate [persistence and spectral estimates](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/main.lean#L53-L59) of the stronger window bound open.
