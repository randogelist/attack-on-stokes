# What determines the critical Collatz moment?

**Paper derivation · 30 December 2026 · Conditional on the specified arithmetic inputs**

For the Euler product of (P9) in [Prime Transfer, revision 4](Inputs.md), the [earlier derivation](Prime-transfer-arithmetic.md#3-the-critical-moment-of-the-indexed-euler-product) gave divergence at the critical exponent. Here we compute the leading term. A single positive sum over starts that **miss the deadline but eventually succeed** determines whether the critical growth is logarithmic or larger.

## 1. Statement

Let $p_n$ be the $n$th prime, $d(n)=\mathbf1_{\tau(n)>8\lceil\log_2 n\rceil}$, $F(n)=\mathbf1_{\tau(n)=\infty}$, and $b=1-\delta_1$. Put

$$
E=\{n:d(n)=1,\ \tau(n)<\infty\},\qquad
L(y)=\sum_{\substack{n\in E\\p_n\le e^y}}\frac1{p_n},
\qquad Z(s)=\prod_{d(n)=1}(1-p_n^{-s})^{-1}.
$$

Use AX1, giving density $b$ for each of $F$ and $d$ and hence zero density for $E$. Use also (P25) at infinite time and the classical prime inputs of the earlier derivation. Under these assumptions there is a real constant $C$ such that

$$
\log Z(1+h)=b\log(1/h)+C+L(1/h)+o(1).
\tag{1}
$$

For $b>0$, set $r=1/b$. Then for every fixed $T>0$,

$$
\int_{-T}^T |Z(1+h+it)|^r\,dt
\ \sim\ 2e^{rC}\int_1^{1/h} e^{rL(y)}\,\frac{dy}{y}
\qquad(h\downarrow0).
\tag{2}
$$

In particular the quotient of the moment by $\log(1/h)$ tends to $2e^{r(C+L(\infty))}$ if $\sum_{n\in E}1/p_n$ converges, and to infinity otherwise. The real factor $h^b Z(1+h)$ tends to $e^{C+L(\infty)}$, allowing infinity, even when $b=0$.

## 2. Separating genuine failures from delayed successes

By [the branch recurrence and its two integrations](Prime-transfer-arithmetic.md#3-the-critical-moment-of-the-indexed-euler-product), $\sum_n(F(n)-b)/p_n$ converges. Higher prime powers are absolutely summable at 1. Comparing the logarithm with $b\log\zeta(1+h)$ and using $d=F+\mathbf1_E$ gives

$$
\log Z(1+h)=b\log(1/h)+C+\sum_{n\in E}p_n^{-1-h}+o(1),
$$

where $C=\sum_n(F(n)-b)/p_n+\sum_n\sum_{j\ge2}(d(n)-b)/(j p_n^j)$, with the first sum taken in increasing order.

Write $\Theta_E(x)=\sum_{n\in E,\,p_n\le x}\log p_n$. The prime number theorem and zero index density imply $\Theta_E(x)=o(x)$. Put $Y=1/h$. On $p_n\le e^Y$ the cost of dropping $p_n^{-h}$ is at most $h\sum_{n\in E,\,p_n\le e^Y}(\log p_n)/p_n=o(1)$ by partial summation. On $e^{jY}<p_n\le e^{(j+1)Y}$ for $j\ge1$ the weighted tail is at most

$$
O\left(e^{-j}\,\frac{1+Y}{jY}
\sup_{x\ge e^Y}\frac{\Theta_E(x)}x\right).
$$

This follows by partial summation with the log weight and division by $jY$. Summing gives $o(1)$ and proves (1). The same estimate on $e^Y<p_n\le e^{cY}$ with fixed $c>1$ shows $L(cY)-L(Y)\to0$. This also holds for $0<c<1$ by rescaling. In particular $W(y)=e^{rL(y)}$ is nondecreasing and slowly varying.

## 3. Local mass of the positive coefficients

Assume $b>0$. Put $\alpha=r/2$, $\beta=\alpha b=1/2$. Let $c(n)$ be the nonnegative coefficients of $Z^\alpha$ from §7 of Prime Transfer, and write $A(x)=\sum_{n\le x}c(n)/n$, $N(x)=\sum_{n\le x}c(n)$ and $B(y)=A(e^y)$. The logarithmic derivative gives

$$
\sum_{n\le x} c(n)\log n=\alpha\sum_{j\le x} c(j)\Psi(x/j),
\qquad \Psi(x)=\sum_{\substack{d(n)=1,\,k\ge1\\p_n^k\le x}}\log p_n
=bx+o(x).
$$

Here $\Psi(x)=O(x)$. Splitting at $\sqrt{x}$ first yields $N(x)\ll x A(x)/\log x$. For fixed $M>1$ this gives $A(x)-A(x/M)\le M N(x)/x=o(A(x))$. Split the derivative sum at $j=x/M$ and then let $M$ grow. The result is $(\beta+o(1))xA(x)$. The change from $\log n$ to $\log x$ costs $\int_1^x N(t)\,dt/t=o(xA(x))$. Thus

$$
N(x)=(\beta+o(1))\frac{x A(x)}{\log x}.
\tag{3}
$$

The continuous function $V(y)=B(y)-e^{-y}N(e^y)=\int_0^y e^{-v}N(e^v)\,dv$ satisfies $V(y)\sim B(y)$ and $(\log V)'=(\beta+o(1))/y$ almost everywhere at large $y$. Integration gives $B(cy)/B(y)\to c^\beta$ for fixed $c>0$. Also for $c\ge1$ the ratio is bounded by a constant times $c^{\beta+1}$ at large $y$, and for $c\le1$ it is at most one.

By positivity, $Z(1+1/y)^\alpha=\int_0^\infty e^{-t}B(ty)\,dt$. Dominated convergence and (1) now give

$$
B(y)\sim\frac{e^{\alpha C}}{\Gamma(3/2)}\sqrt y\,e^{\alpha L(y)}.
\tag{4}
$$

Define the positive measure $\nu=\sum_n c(n)n^{-1}\delta_{\log n}$. For any fixed bounded interval $(u,v]$, equation (3) and partial summation give

$$
\nu((y+u,y+v])\sim(v-u)A_0(y),\qquad A_0(y)=\frac{B(y)}{2y}.
\tag{5}
$$

Indeed $e^{-w}N(e^w)\sim A_0(y)$ uniformly on bounded translates $w=y+O(1)$. The two endpoint terms cancel to $o(A_0(y))$, and the integral has length $v-u$. Individual endpoints contribute $o(A_0(y))$ by enclosing them in arbitrarily short fixed intervals. In particular the translated measures normalized by $A_0(y)$ converge locally to Lebesgue measure.

## 4. Recovering the critical integral

Take a smooth compactly supported weight $g$ on the time line and use $\widehat g(x)=\int g(t)e^{-itx}\,dt$. Absolute convergence gives

$$
\int g(t)|Z(1+h+it)|^r\,dt
=\iint e^{-h(u+v)}\widehat g(u-v)\,d\nu(u)\,d\nu(v).
\tag{6}
$$

Partition each axis into intervals $[j,j+1)$, $j\ge0$. Fix an integer difference $l$ and compare shells $j$ and $j+l$. For $j\to\infty$ and $h\to0$, their contribution divided by $e^{-2hj}A_0(j)^2$ tends to

$$
K_l=\int_0^1\int_0^1\widehat g(x-y-l)\,dx\,dy.
$$

This follows by (5) on both translated intervals, since the remaining exponential factor tends uniformly to 1 for fixed $l$. The denominator sum $D(h)=\sum_{j\ge1}e^{-2hj}A_0(j)^2$ diverges by (4), so finitely many starting shells have negligible mass at each fixed separation. The sum for that separation is $(K_l+o(1))D(h)$.

To pass from fixed to all separations, put $a_j=e^{-hj}\nu([j,j+1))$. By (5), $\sum a_j^2=O(1+D(h))$. The absolute contribution for $l$ is bounded by $C_g(1+|l|)^{-3}\sum_j a_j a_{j+l}$ with negative indices assigned zero. Cauchy–Schwarz bounds the last sum by $\sum a_j^2$. The tails are therefore uniformly negligible after division by $D(h)$. Summing the constants tiles the real line in the second integral, yielding $\sum_l K_l=\int_{\mathbb R}\widehat g(t)\,dt=2\pi g(0)$. Thus (6) equals $(2\pi g(0)+o(1))D(h)$. Smooth lower and upper cutoffs for $[-T,T]$ that both equal one near zero give the same leading term for the interval.

Since $\Gamma(3/2)^2=\pi/4$, equation (4) gives

$$
D(h)\sim\frac{e^{rC}}{\pi}\int_1^\infty e^{-2hy}W(y)\,\frac{dy}{y}.
$$

The unit-interval sum and integral are asymptotic because $W(j+1)/W(j)\to1$, and the integral diverges. Put $Y=1/h$. On $[1,Y]$ the error of replacing the exponential by one is $O(W(Y))$ by monotonicity. Above $Y$, slow variation implies $W(2y)\le2W(y)$ eventually, so summing exponentially damped dyadic intervals costs $O(W(Y))$. For each fixed $K>1$ the integral on $[Y/K,Y]$ without the exponential is at least $W(Y/K)\log K\sim W(Y)\log K$. Letting $K$ grow shows the errors are lower order. This proves (2).

## 5. What can and cannot be inferred

If $L(\infty)<\infty$, the mean of $W(y)$ with respect to $dy/y$ on $[1,Y]$ tends to $e^{rL(\infty)}$. If $L(\infty)=\infty$, the mean tends to infinity by monotonicity. In either case the critical leading term comes from an arbitrarily small fixed neighborhood of $t=0$, since (2) is independent of fixed $T>0$.

For the restricted product $Z_R$ of (P24), set $U=Z/Z_R$. Under (P23) both $U$ and its reciprocal are bounded and continuous at the boundary. The leading term in (2) for $Z_R$ is consequently multiplied by $|U(1)|^{-r}$. To see this, first discard the complement of a small fixed neighborhood of zero at negligible relative cost, then use continuity and shrink the neighborhood.

Even $L(\infty)<\infty$ would control only the late starts that eventually succeed. A separate estimate is required to rule out genuine failures. The assumption $b>0$ in (2) specifies the case where a finite critical exponent exists. It says nothing about whether Collatz actually lies in that case.

[Arithmetic pairing and finite audit](Prime-transfer-pairing.md) · [Earlier arithmetic note](Prime-transfer-arithmetic.md)
