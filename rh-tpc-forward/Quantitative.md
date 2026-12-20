# Ordinary RH and the mixed comparison give a lower bound for twin primes

This paper proof uses the precise [mixed comparison](../attack-on-tpc/AttackOnTPC/RHTPC/Spine/Definitions.lean). It gives a quantitative strengthening of the cofinal conclusion sought in [the Lean root](ForwardTPC/main.lean). The numerical bound at all large cutoffs is a paper result only.

Write $P(X)$ for the number of primes $3\le p\le X$ with $p+2$ prime. Assuming ordinary RH and CX, we obtain

$$
\liminf_{X\to\infty}\frac{P(X)\log^2 X}{X}
\ \ge\ \mathfrak S_2-1,\qquad
\mathfrak S_2=2\prod_{p>2\ \mathrm{prime}}\left(1-\frac1{(p-1)^2}\right)
\ \ge\ \frac4\pi>1 .
$$

All cutoffs are integers. The classical ingredients include the integrated explicit formula for zeta, the prime number theorem with its classical error term and the Bombieri–Vinogradov theorem. In particular this argument needs no conjecture on zeros of nonprincipal Dirichlet $L$-functions.

## 1. Enough control on the negative part of the ranks

Use $h(n)=H_{n^2}-H_n$, $C(n)=\sum_{j=2}^n1/h(j)$, $a_i=\min\{n\ge2:C(n)\ge i\}$ and $D(k)=\sum_{i=1}^k(p_i-a_i)$, with $p_1=2$. Write $v_-=\max(0,-v)$ and $\pi(m)$ for the number of primes up to $m$.

For $x\ge 2$ the integrated explicit formula gives
$$
F(x)=\sum_{j\le x}(x-j)\Lambda(j)
=\frac{x^2}{2}-\sum_\rho\frac{x^{1+\rho}}{\rho(1+\rho)}+O(x).
$$
The sum runs over the nontrivial zeros with multiplicity. The zero count $N(T)=O(T\log T)$ gives absolute summability of $1/|\rho(1+\rho)|$ by dyadic subdivision. RH therefore gives $F(x)\le x^2/2+K x^{3/2}$ with some constant $K$. Only the upper bound is needed.

Put $T_n(v)=\sum_{j=2}^n(n+1-j)v_j$ and $v_j=1-\mathbf 1_{\mathbb P}(j)\log j$. Since $\mathbf 1_{\mathbb P}(j)\log j\le\Lambda(j)$,
$$
T_n(v)\ge n(n-1)/2-F(n+1)\ge -K' n^{3/2}.
$$
Increase $K'>0$ to include the finite prefix. As $T_n(j^{-1/2})\ge n(n-1)/(2\sqrt n)\ge n^{3/2}/4$ for $n\ge2$, the adjusted sequence $b_j=v_j+4K'/\sqrt j$ satisfies $Q_n=T_n(b)\ge0$.

For $w_j=1/\log j$, two finite differences, starting with $Q_0=Q_1=0$, give
$$
T_n(w b)=w_nQ_n+
\sum_{j=2}^{n-1}
\left[2(w_j-w_{j+1})+(n-1-j)(w_j-2w_{j+1}+w_{j+2})\right]Q_j\ge0.
$$
Indeed $w$ is positive, decreasing and convex. The cost $T_n(w_j/\sqrt j)$ is $O(n^{3/2}/\log n)$ by splitting at $\sqrt n$ and using $\sum_{j\le y}j^{-1/2}\le 2\sqrt y$. For the initial segment the cost is $O(n^{5/4})$. Thus $(T_n(wv))_-=O(n^{3/2}/\log n)$.

Since $h(j)=\log j+O(1/j)$, the reciprocal differences are absolutely summable by comparison with $1/(j\log^2 j)$. Taking floors costs at most one per sample. Consequently
$$
U_n=\sum_{m=2}^n(\lfloor C(m)\rfloor-\pi(m))=T_n(wv)+O(n).
$$

For $k=\lfloor C(n)\rfloor$, summing the counting functions gives
$$
U_n=\sum_{i=1}^k(n+1-a_i)-\sum_{i=1}^{\pi(n)}(n+1-p_i)
\le \sum_{i=1}^k(p_i-a_i)=D(k).
$$
The prime sum being subtracted is maximal over all prefix lengths. Since the increments of $C$ are eventually at most one, $\lfloor C(a_k)\rfloor=k$ eventually. The PNT and $C(n)\sim n/\log n$ give $a_{\pi(m)}\sim m$. A linear upper bound and divergence also suffice for the little-oh estimate. Hence
$$
D(\pi(m))_- = O(m^{3/2}/\log m),\qquad
B(X)=\sum_{m=2}^X D(\pi(m))_-^2=O(X^4/\log^2 X).
$$
For the last sum, split at $\sqrt X$. No eventual sign assertion on $D$ enters the proof.

### Why the exponent four is the exact threshold for this argument

The [reverse Mellin argument](../attack-on-tpc/AttackOnTPC/RHTPC/ReverseProof/main.lean) supplies a converse without CX. Combining its fourth-power test with Section 1 gives the following paper equivalences.

$$
\begin{aligned}
\mathrm{RH}
&\iff \left(\exists K>0\ \forall n\gg1,\ F(n)\le n^2/2+K n^{3/2}\right)\\
&\iff B(X)=o(X^4)\\
&\iff \left(\forall\varepsilon>0\ \forall N\ \exists X\ge N,\ B(X)\le X^{4+\varepsilon}\right).
\end{aligned}
$$

In fact the first bound gives subquartic energy by the argument above, and subquartic energy gives the cofinal bound by taking $B(X)\le X^4$ eventually. For the last implication back to RH, use `rh_of_fourth_bound`. Equivalently, if RH fails, the reverse estimate yields a fixed $\delta>0$ with $B(X)>X^{4+\delta}$ eventually. See `eventual_B_growth` in [SmallCutoffs](../attack-on-tpc/AttackOnTPC/RHTPC/ReverseProof/Spine/SmallCutoffs.lean) applied to `reverse_mellinRates`.

Consequently the liminf of $B(X)/X^4$ is either zero or positive infinity. The first case is exactly RH. The equivalences here are a composition on paper. The forward Lean root does not import the reverse root.

## 2. A positive main term at every sufficiently large cutoff

Put $Y=\lfloor(X+2)^{1/3}\rfloor$. Switching the small-divisor sum yields
$$
M(X)=-\sum_{\substack{d\le Y\\d\ \mathrm{odd}}}\mu(d)\log d
  \sum_{\substack{3\le p\le X\\p\ \mathrm{prime}\\p\equiv-2\bmod d}}\log p.
$$
Only odd divisors occur since $p\ge3$ is prime. Every such residue is reduced. Bombieri–Vinogradov with log saving exponent 2 applies since $Y\le X^{2/5}\le\sqrt X/(\log X)^A$ eventually for any fixed $A$. Replacing the inner prime sum by the corresponding von Mangoldt sum costs $O(\sqrt X\log^2 X)$ per modulus by counting proper powers and the omitted prime 2. After multiplying by at most $\log Y$ and summing over $d\le Y$, this contributes $o(X)$. The weighted progression error is $O(X/\log X)$, including modulus 1 by the PNT. Thus
$$
M(X)/X=-\sum_{d\le Y} f(d)\log d+o(1),\qquad
f(d)=\mathbf 1_{2\nmid d}\,\mu(d)/\varphi(d).
$$

Write $f=u*g$ as a Dirichlet convolution with $u(n)=\mu(n)/n$. The multiplicative function $g$ has $g(1)=1$ and, for $a\ge1$,
$$
g(2^a)=2^{-a},\qquad g(p^a)=-\frac{p^{-a}}{p-1}\quad(p>2).
$$
Checking the coefficients on prime powers proves the identity. We have $\sum |g(n)|n^{1/2}<\infty$ since the local sums over positive powers are $O(p^{-3/2})$ for odd primes. In particular $\sum |g(n)|(1+\log n)<\infty$.

The classical zero-free-region estimate $\sum_{n\le t}\mu(n)\ll t\exp(-c\sqrt{\log t})$ gives convergence by partial summation of
$$
J(t)=\sum_{n\le t}u(n)\to0,\qquad
L(t)=-\sum_{n\le t}u(n)\log n\to1 .
$$
The values follow by taking the right limits of $1/\zeta(1+s)$ and its derivative at $s=0$, since $1/\zeta(1+s)=s+O(s^2)$. Both partial sums are bounded. Dominated convergence now justifies
$$
-\sum_{d\le Y} f(d)\log d
=\sum_{b\le Y} g(b)\left[L(Y/b)-(\log b)J(Y/b)\right]
\longrightarrow\sum_b g(b)=\mathfrak S_2 .
$$
Each odd prime contributes the factor $1-(p-1)^{-2}$. Extending the product to all positive even denominators only decreases it. Wallis's product gives $2\prod_{m\ge1}(1-1/(4m^2))=4/\pi$.

## 3. Where the arithmetic assumption enters

For the complementary divisors write
$$
L_X=\sum_{3\le p\le X,\ p\ \mathrm{prime}}\log p
\sum_{\substack{d\mid p+2\\d>Y}}\mu(d)\log d .
$$
The repository's $R(X)$ uses $h$ in place of each logarithm. The outer replacement costs at most $O(\log X\sum_{n\le X+2}\tau(n)/n)=O(\log^3 X)$, where $\tau$ counts divisors. The inner replacement costs $O((\log X)/Y\sum_{n\le X+2}\tau(n))=O(X\log^2 X/Y)$. Both are $o(X)$.

Möbius inversion gives $\Lambda(n)=-\sum_{d\mid n}\mu(d)\log d$. Thus $M(X)-L_X$ counts twin mass plus the contribution from $p+2$ a proper prime power, which is $O(\sqrt X\log^3 X)$. Write $W(X)=\sum_{3\le p\le X,\ p,p+2\ \mathrm{prime}}\log p\log(p+2)$. We have shown
$$
\frac{W(X)}X=\mathfrak S_2-\frac{R(X)}X+o(1).
$$
This identity by itself is unconditional. It isolates the large-divisor remainder exactly at the scale of interest.

Now apply the **unchanged CX**. The eventual inequality $S(X)+X^3R(X)\le X^4+B(X)/2$ and $S(X)\ge0$ imply
$$
\frac{W(X)}X\ge \mathfrak S_2-1-\frac{B(X)}{2X^4}+\frac{S(X)}{X^4}+o(1).
$$
Section 1 makes the negative correction vanish under RH. Using $W(X)\le P(X)\log X\log(X+2)$ proves the claimed lower bound. This is a lower bound only. The Hardy–Littlewood asymptotic would require sharper information about $R(X)$.

The same calculation shows that for infinitude alone even $\liminf_{X\to\infty} B(X)/X^4<2(\mathfrak S_2-1)$ would suffice under CX, by passing to a subsequence. The conjectural comparison is still essential here.

## 4. A quantitative consequence of counting the surviving twins

Keep RH and CX. Put $Z=\lceil X\log^3 X\rceil$. Section 3 gives $P(Z)\gg Z/\log^2 Z$, so $P(Z)>2P(X)$ for large $X$ by the trivial $P(X)\le X$. Each twin start $p\in(X,Z]$ survives the sieve at $Z$, since $p+2$ is prime and exceeds $(Z+2)^{1/3}$. Its contribution is $B(p)\ge B(X)$. The inequality in Section 3 gives $S(Z)\le Z^3 W(Z)$ eventually, since $\mathfrak S_2-1>0$ and $B(Z)=o(Z^4)$. Hence
$$
B(X)P(Z)/2\le S(Z)\le Z^3P(Z)\log^2(Z+2),\qquad
B(X)\ll X^3\log^{11} X.
$$
This avoids any upper-bound sieve for twins. In particular $B(X)/X^4$ now is smaller than every fixed negative power of the logarithm.

For any fixed $A>0$, use Bombieri–Vinogradov with exponent $A+2$ in Section 2. In the convolution split at $b=\sqrt Y$. For $b\le\sqrt Y$ the quantitative Möbius estimate gives $J(Y/b)=O_A((\log Y)^{-A})$ and $L(Y/b)=1+O_A((\log Y)^{-A})$, where $J(t)$ denotes the partial sum in Section 2. For $b>\sqrt Y$ the bound $\sum |g(b)| b^{1/2}<\infty$ makes the tail with weight $1+\log b$ of order $O(Y^{-1/8})$. The weight and power errors in Section 3 are smaller than $X/\log^A X$ for large $X$. Reapplying CX gives
$$
W(X)\ \ge\ (\mathfrak S_2-1)X-O_A(X/\log^A X).
$$
All the estimates in this section are conditional on the same RH and CX. The stronger rate is a paper corollary, separate from the cofinal Lean target.
