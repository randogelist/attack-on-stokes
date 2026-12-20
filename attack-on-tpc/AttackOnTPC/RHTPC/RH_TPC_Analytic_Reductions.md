# Reducing the analytic inputs for RH and ordinary twin primes

**20 December 2026 · AttackOnTPC.RHTPC**

The implication in [main.lean](https://github.com/randogelist/attack-on-stokes/blob/bb723c931c0bdc886e81ec4a4fba04aeacabc9bb/attack-on-tpc/AttackOnTPC/RHTPC/main.lean) admits three alternative sets of analytic hypotheses. The frozen arithmetic conjecture remains

$$
\mathrm{CX}_{\rm mixed}:\quad S(X)+X^3R(X)\le X^4+\tfrac12 B(X)
\quad\text{for all sufficiently large integers }X.
$$

Here TPC means $\forall N\ \exists p\ge N$ with both $p$ and $p+2$ prime. The native work check on the linked revision accepted the following implication.

$$
\boxed{(\texttt{IntegratedEstimate}\land\texttt{DeficitTest}\land
\texttt{AbelWindows})\Longrightarrow
\bigl(\mathrm{CX}_{\rm mixed}\Rightarrow(\mathrm{RH}\iff\mathrm{TPC})\bigr).}
$$

The three hypotheses are open Lean obligations. The arguments below give their proposed mathematical derivations. The sole-CX statement is the target `ConditionalClosure`. No proof of CX, unconditional equivalence, or final certification is claimed.

| Original obligation | Intermediate sufficient input | Latest sufficient input | Part checked in Lean |
|---|---|---|---|
| `ExplicitMargin` | `DiscreteMargin` | `IntegratedEstimate` | Inject square indices into the prime-power terms, absorb the lower-order error, then sum by parts twice |
| `MobiusMain` and `MeanAP` | `SmallMainGap` | `AbelWindows` | Extract a signed surplus at arbitrarily large cube cutoffs, then derive cofinal twin mass |
| `LocalizedMoments` | `DeficitTest` | `DeficitTest` | Bound one integer deficit sum at any large twin start by Cauchy–Schwarz and the sieve inequality |

The three routes compared here are `conditionalClosure_of_bounds`, `conditionalClosure_of_discrete` and `conditionalClosure_of_windows`. They share the original target and use different sufficient inputs. In particular, the latest route bypasses the assertion that each of the two separate small-divisor asymptotics holds. It does not derive either asymptotic from its replacement.

### Definitions

The [freeze note](https://github.com/randogelist/attack-on-stokes/blob/bb723c931c0bdc886e81ec4a4fba04aeacabc9bb/attack-on-tpc/AttackOnTPC/RHTPC/RH_TPC_CX_FREEZE.md) gives the full source of the comparison. With $H_n=\sum_{i=1}^n1/i$, set $h(m)=H_{m^2}-H_m$, $C(n)=\sum_{m=2}^n1/h(m)$, $a_k=\min\{n\ge2:C(n)\ge k\}$ and $D_k=\sum_{i=1}^k(p_i-a_i)$, where $p_i$ is the $i$th prime. Put $v_-=\max(0,-v)$ and

$$
B(X)=\sum_{n=2}^X (D_{\pi(n)})_-^2,\qquad P_X=\prod_{\substack{q\ {\rm prime}\\q^3\le X+2}} q.
$$

The outer sums below run over prime starts.

$$
S(X)=\sum_{\substack{2<p\le X\\(p+2,P_X)=1}}B(p),\qquad
R(X)=\sum_{2<p\le X} h(p)\sum_{\substack{d\mid p+2\\d^3>X+2}}\mu(d)h(d).
$$

For $U_n=\sum_{m=2}^n(\lfloor C(m)\rfloor-\pi(m))$ and the logarithmic sum $T_n$ below, the original finite arguments give

$$
D_{\pi(n)}\le U_n\le D_{\lfloor C(n)\rfloor},\qquad |U_n-T_n|\le(1+h(2)^{-1})n.
$$

## 1. From the integrated von Mangoldt sum to the positive margin

For $n\ge 2$, write $I_n=\mathbf 1_{\{n\ {\rm prime}\}}$ and put

$$
z_n=1-I_n\log n,\qquad Z_n=\sum_{j=2}^n z_j,\qquad
Q_n=\sum_{j=2}^n(n+1-j)z_j.
$$

Set $w_n=1/\log n$, $\delta_n=w_n-w_{n+1}$,
$Y_n=\sum_{j=2}^n w_j z_j$, and $T_n=\sum_{m=2}^n Y_m$.
These last two sums are exactly $\operatorname{logCount}(n)-\pi(n)$
and $\operatorname{logSignal}(n)$ in the Lean sources.

### Finite transfer

**Claim.** If $Q_n\ge0$ for $n\ge N\ge2$, then for some $K>0$
depending only on the data at $N$,

$$
T_n\ge \frac{Q_n}{\log n}-Kn\qquad(n\ge N).
$$

To see why the inequality is one-sided, note that

$$
\delta_n=\frac{\log(n+1)-\log n}{\log n\,\log(n+1)}.
$$

The numerator decreases because the increment lies between
$1/(n+1)$ and $1/n$. The denominator increases and is positive.
Thus $\delta_n\ge\delta_{n+1}\ge0$.

Use the two remainders

$$
s_n=Y_n-w_n Z_n-\delta_n(Q_n-Z_n),\qquad f_n=T_n-w_n Q_n .
$$

From $Z_{n+1}=Z_n+z_{n+1}$, $Q_{n+1}=Q_n+Z_{n+1}$,
$Y_{n+1}=Y_n+w_{n+1}z_{n+1}$ and $T_{n+1}=T_n+Y_{n+1}$
one gets the exact identities

$$
\begin{aligned}
s_{n+1}-s_n&=(\delta_n-\delta_{n+1})Q_n,\\
f_{n+1}-f_n&=s_n+2\delta_nQ_n .
\end{aligned}
$$

For $n\ge N$ the first identity gives $s_n\ge s_N$, and the
second gives $f_n\ge f_N+(n-N)s_N$. Taking
$K=1+|s_N|+|f_N|$ proves the claim. If $Q_n\ge c n^{3/2}$
eventually for any $c>0$, the estimate $\log n=o(\sqrt n)$ gives
$(\log n)T_n\ge(c/2)n^{3/2}$ eventually. More precisely, every fixed
constant below $c$ works. The existing linear comparison
$|T_n-U(n)|\le \operatorname{sampleConstant}\,n$ then yields
$U(n)/n\to+\infty$. No upper bound on $Q_n$ is used.

### Square injection using the integrated estimate twice

Let $\Lambda$ be the von Mangoldt function. Put $x=n+1$,
$m=\lfloor\sqrt n\rfloor$, and

$$
F(y)=\sum_{2\le j\le y}(y-j)\Lambda(j)=\int_0^y\psi(t)\,dt,
\qquad \psi(t)=\sum_{j\le t}\Lambda(j).
$$

For each $j\ge2$, the square $j^2$ is composite and
$\Lambda(j^2)=\Lambda(j)$. Squaring preserves the set of prime divisors,
so both sides equal $\log p$ if there is just one such prime $p$,
and both vanish otherwise. The difference $\Lambda(k)-I_k\log k$
is nonnegative for every $k$. Keep only the indices $k=j^2$
for $2\le j\le m$. This gives a finite lower bound

$$
\begin{aligned}
Q_n
&=\frac{n(n-1)}2-F(x)+
  \sum_{k=2}^n(x-k)(\Lambda(k)-I_k\log k)\\
&\ge\frac{n(n-1)}2-F(x)+\sum_{j=2}^m(x-j^2)\Lambda(j)\\
&\ge\frac{n(n-1)}2-F(x)+mF(m).
\end{aligned}
$$

The last line uses $x-j^2\ge(m-j)(m+j)\ge m(m-j)$.
The shift from $x^2/2$ to $n(n-1)/2$ costs exactly $(3n+1)/2$.

The following two eventual inequalities suffice for the Lean reduction.

$$
 F(n)\ge n^2/3,\qquad
 F(n+1)\le n(n-1)/2+n\sqrt n/8 .
$$

For large $n$, both apply at the required arguments and
$m\ge(3/4)\sqrt n$. Thus $mF(m)\ge (9/64)n^{3/2}$ and
$Q_n\ge n^{3/2}/64$. This proves the transfer with rational constants.
The only arithmetic identity needed in addition to the basic values of
$\Lambda$ is its invariance under squaring.

### Classical analytic input on RH

The classical integrated explicit formula for $\psi$ gives

$$
\frac{x^2}{2}-F(x)
=\sum_\rho\frac{x^{1+\rho}}{\rho(1+\rho)}+O(x),
$$

where nontrivial zeros are counted with multiplicity. On RH the sum is
absolutely convergent and has modulus at most

$$
x^{3/2}\sum_\rho\frac1{|\rho|^2}
=x^{3/2}\bigl(2+\gamma_{\mathrm E}-\log(4\pi)\bigr).
$$

Here $|1+\rho|\ge|\rho|$ and on RH $|\rho|^2=\rho(1-\rho)$.
The classical zero sum follows by subtracting the logarithmic derivatives
of the Hadamard product of $\xi$ at 1 and 0, then using
$\xi(s)=\xi(1-s)$ and the Laurent expansion of $\zeta$ at 1.
The constant is about $0.046192$. This proves both eventual inequalities
above. In fact $mF(m)=(1/2+o(1))n^{3/2}$, so

$$
\liminf_{n\to\infty}\frac{Q_n}{n^{3/2}}
\ge \frac12-\bigl(2+\gamma_{\mathrm E}-\log(4\pi)\bigr)>0.4538.
$$

For the sharper constant one can keep the full square contribution.
Since $\psi(t)-\sum_{p\le t}\log p\ge\psi(\sqrt t)$, it is at least

$$
\int_0^x \psi(\sqrt t)\,dt
= 2\sqrt{x}F(\sqrt{x})-2\int_0^{\sqrt{x}}F(u)\,du
=\frac23 x^{3/2}+O(x^{5/4}).
$$

The final equality uses the same estimate $F(u)=u^2/2+O(u^{3/2})$
for $u\ge2$. This raises the lower limit to at least
$2/3-(2+\gamma_{\mathrm E}-\log(4\pi))>0.6204$.
Neither argument needs a separate prime number theorem input.

The Lean input `IntegratedEstimate` uses the single bound $|F(k)-k^2/2|\le k\sqrt k/16$ eventually on RH. The zero sum above is strictly less than $1/16$, so the $O(k)$ term can be absorbed on paper. For $n\ge4096$, $(n+1)\sqrt{n+1}\le(36/25)n\sqrt n$ and the shift $(3n+1)/2$ is at most $(1/8-36/400)n\sqrt n$. Consequently this one input gives both displayed inequalities needed by the finite transfer. The square identity is Mathlib's `ArithmeticFunction.vonMangoldt_apply_pow`. The zero-weight term at $n+1$ allows the square comparison for all $m^2\le n+1$.

## 2. A finite signed average in place of two asymptotics

At a cube cutoff $X=k^3$ the small divisors are exactly the odd $d\le k$ because $(k+1)^3>k^3+2$ for $k\ge1$. Let

$$
\begin{aligned}
A_k&=-\sum_{\substack{d\le k\\d\ {\rm odd}}}\frac{\mu(d)\log d}{\varphi(d)},\\
E_k&=\frac1{k^3}\sum_{\substack{d\le k\\d\ {\rm odd}}}\mu(d)\log d
  \left(\sum_{\substack{2<p\le k^3\\ d\mid p+2}}\log p-\frac{k^3}{\varphi(d)}\right).
\end{aligned}
$$

The inner sum runs over primes. The exact sign is
$\operatorname{smallMain}(k^3)/k^3=A_k-E_k$.
The forward argument only uses a fixed positive surplus above $1$ at arbitrarily large cutoffs. With $s>0$ define

$$
g_s(k)=\frac{k^{-s}-k^{-2s}}{s\log k}
       =\frac1s\int_s^{2s} k^{-u}\,du,\qquad
v_s(k)=g_s(k)-g_s(k+1),\qquad k\ge2.
$$

In particular $v_s(k)\ge0$, $\sum_{k=N}^K v_s(k)\le1$, and $v_s(k)\to0$ for fixed $k$ as $s\downarrow0$.

**Finite input `AbelWindows`.** For every integer $N\ge2$ there exist $s>0$ and $K\ge N$ with

$$
\sum_{k=N}^K v_s(k) A_k\ge \frac98,\qquad
\sum_{k=N}^K v_s(k) E_k\le\frac1{16}.
$$

Subtracting gives at least $17/16$. Since the weights have mass at most one, some $k\ge N$ has $A_k-E_k\ge 1+1/32$. This gives `SmallMainGap` with $\delta=1/32$. The theorem `smallMainGap_of_windows` uses only the displayed finite bounds and the stated weight properties.

### Coefficient estimate without a pointwise Möbius limit

Use $F$ locally for the odd Dirichlet series in this section. For $s>0$ set $F(s)=\sum_{d\ {\rm odd}}\mu(d)/(\varphi(d)d^s)$. Absolute convergence follows from the Euler product since $\sum_{p>2} p^{-s}/(p-1)$ converges. Summing the successive differences $v_s$ gives

$$
\sum_{k=2}^\infty v_s(k) A_k
= -\sum_{\substack{d\ge3\\d\ {\rm odd}}}\frac{\mu(d)\log d}{\varphi(d)}g_s(d)
=\frac{F(2s)-F(s)}s.
$$

The absolute double sum is bounded by $s^{-1}\sum_{d\ {\rm odd}}|\mu(d)|/(\varphi(d)d^s)$. For the limit, factor

$$
F(s)=\frac{G(s)}{\zeta(1+s)},\qquad
G(s)=\frac1{1-2^{-1-s}}
\prod_{p>2}
\left(1-\frac{p^{-s}}{p(p-1)(1-p^{-1-s})}\right).
$$

For $s\ge0$ each subtracted term is at most $(p-1)^{-2}$. The product therefore extends continuously to zero. Since $s\zeta(1+s)\to1$, the quotient $F(s)/s$ tends to $G(0)$. The same limit holds for $(F(2s)-F(s))/s$. The elementary telescope $\prod_{j\ge2}(1-j^{-2})=1/2$ and the omission of $j=3,5$ from the set of numbers $p-1$ for odd primes give

$$
G(0)=2\prod_{p>2}(1-(p-1)^{-2})
\ \ge\ \frac{1}{(1-3^{-2})(1-5^{-2})}
=\frac{75}{64}>\frac98.
$$

This proves the coefficient margin for the infinite weighted sum, with room for finite truncation. No PNT error estimate for $\sum_{d\le x}\mu(d)$, differentiation of a limiting series, or assertion that $A_k$ converges is needed.

### The remaining distribution estimate

A sufficient paper input, with both signs preserved, is

$$
\liminf_{s\downarrow0}\sum_{k=2}^\infty v_s(k) E_k<\frac1{16}.
\tag{R}
$$

For fixed $s>0$ the series is absolutely convergent. The prime row has at most $k^3/d+1$ starts and each weight is at most $3\log k$. Its normalized total contribution is $O(\log^3(2k))$. The totient terms are absolutely summable after weighting by the same argument as for $A_k$. The prime-row bound is summable against $v_s(k)\le 2s k^{-s-1}$.

For fixed $N$, removing $k<N$ changes both weighted sums by $o(1)$ as $s\downarrow0$. Choose $s$ on a sequence witnessing (R) so that both infinite tails from $N$ have strict slack. Truncate at a common $K$ preserving both inequalities. This is precisely `AbelWindows`. A one-sided average suffices even if individual rows oscillate substantially.

The classical Bombieri–Vinogradov theorem gives a stronger estimate. The residue $-2$ is coprime to every odd $d$, and $d\le X^{1/3}$ is within its range for large $X$. The $\log d$ weight costs one logarithm. Removing prime powers from the $\psi$ version costs $O(X^{1/3}\sqrt X\log^3 X)$ before dividing by $X$. Omitting $p=2$ also costs $o(X)$. Hence $E_k\to0$, which implies (R) by splitting the sum into a fixed prefix and a tail of total weight at most one. This application remains a paper argument.

### From the gap to cofinal twins

On RH the positive margin in Section 1 implies that $U_n$ is eventually nonnegative. At sufficiently large first crossings $a_k$, the rank comparison gives $D_k\ge U_{a_k}\ge0$, so $B$ is bounded. Discarding $S\ge0$ in CX gives $R(X)\le(1+\varepsilon)X$ eventually for any $\varepsilon>0$. At cutoffs with $\operatorname{smallMain}(X)\ge(1+\delta)X$, choose $\varepsilon=\delta/4$. The excess in $R$, the weight replacement and the prime powers consume at most $3\varepsilon X$. Thus the weighted mass of twins is at least $\delta X/4$ at arbitrarily large cutoffs, contradicting eventual constancy if there were only finitely many twins.

## 3. From an off-line zero to one integer deficit test

A single zero to the right of the critical line forces growth at every sufficiently large integer cutoff. The final test uses two cumulative integer sums. The final inequality contains no frequency, phase, moment order, variable exponent or zeros. The complex-analytic derivation is on paper.

### Statement

Keep the frozen $C$, $D$, $B$, $S$, $R$ and mixed sieve hypothesis. Write $\pi(n)$ for the number of primes through $n$. Define

$$
U_n=\sum_{m=2}^n\big(\lfloor C(m)\rfloor-\pi(m)\big),\qquad
W(X)=\sum_{n=2}^X (U_n)_-,\qquad v_-=\max(0,-v).
$$

The harmonic increments defining $C$ are rational. Each $U_n$ is an integer and $W(X)$ is a nonnegative integer. The computation can maintain a running count and a running sum without computing any inverse predictor $a_k$.

**Single-zero estimate.** Suppose $\rho_0$ is any nontrivial zeta zero with $\beta_0=\Re\rho_0>1/2$. For every fixed $1/2<\sigma<\beta_0$,

$$
\boxed{W(X)\ge X^{2+\sigma}\quad\text{for all sufficiently large integers }X.}
\tag{1}
$$

For the reverse implication it suffices to formalize the weaker endpoint

$$
\boxed{\neg\mathrm{RH}\quad\Longrightarrow\quad
 W(X)^2>2X^5\big(1+2H_{(X+2)^2}^{\,3}\big)
 \quad\text{eventually}.}
\tag{2}
$$

The right side is the finite rational expression `deficitCap`. The factor $X$ in place of the sharper $X-1$ below simplifies the finite bound. A strictly integer version replaces $H_{(X+2)^2}$ by $2+2\lfloor\log_2(X+2)\rfloor$. Indeed each block $2^j\le n<2^{j+1}$ contributes at most one to $H_N$, so $H_{m^2}\le1+\lfloor2\log_2 m\rfloor\le 2+2\lfloor\log_2m\rfloor$.

The rank comparison in the frozen paper gives $D_{\pi(n)}\le U_n$, hence

$$
W(X)^2\le(X-1)\sum_{n=2}^X (U_n)_-^2\le(X-1)B(X).
\tag{3}
$$

At every sufficiently large twin start $X$, the last summand of $S(X)$ is $B(X)$. Thus CX and the elementary divisor bound in the paper imply

$$
 B(X)\le2X^3(X-R(X))
 \le2X^4\big(1+2H_{(X+2)^2}^{\,3}\big)
 \qquad(X\ge2).
$$

This contradicts (2) along any unbounded sequence of twin starts. In fact the same upper bound works at each prime $X>2$ for which $\gcd(X+2,P_X)=1$. No claim that these survivor starts are unbounded is needed.

Failure of RH supplies $\rho_0$ by the zeta functional equation. Equation (1) implies (2) since $2\sigma-1>0$ and $H_{(X+2)^2}=O(\log X)$. All these steps use a lower bound at every large cutoff. A limsup alone would not give the contradiction.

### A discrete continuation without a sampled integral

Set $U_0=U_1=0$ and extend $C(1)=L(1)=\pi(1)=0$, where $L(n)=\sum_{m=2}^n1/\log m$. Put $e_n=\lfloor C(n)\rfloor-L(n)$. The telescoping comparison in Section 3 of the freeze note gives $|e_n|\le 1+h(2)^{-1}$. In particular $U_n=O(n^2)$. With $\Delta f_n=f_n-f_{n-1}$ we have, for $n\ge2$,

$$
\Delta^2U_n=\frac1{\log n}-\mathbf1_{n\ {\rm prime}}+\Delta e_n.
\tag{4}
$$

For $\Re s>1$ let $M(s)=\sum_{n\ge2}U_n n^{-s-2}$ and $J(s)=s(s+1)M(s)$. Two finite summations by parts give

$$
\sum_{n\ge2}\Delta^2U_n n^{-s}
=\sum_{n\ge2}U_n\big(n^{-s}-2(n+1)^{-s}+(n+2)^{-s}\big).
$$

For clarity, cutting the left sum at $N$ and the right sum at $N$ gives their difference
$\Delta U_N (N+1)^{-s}+U_N((N+1)^{-s}-(N+2)^{-s})$.
It tends to zero since $\Delta U_N=O(N)$ and $U_N=O(N^2)$.

On each compact $K\subset\{\Re s>0\}$ the second difference in parentheses is

$$
 s(s+1)n^{-s-2}+O_K(n^{-\Re s-3}).
$$

One proof integrates $s(s+1)(n+v+w)^{-s-2}$ over $0\le v,w\le1$ and bounds the error from replacing $n+v+w$ by $n$ by the supremum of the third derivative. Consequently the discrepancy between the right side and $J$ extends holomorphically to $\Re s>0$ by normal convergence. The $\Delta e_n$ series in (4) has the same extension since it equals $\sum_{n\ge2}e_n(n^{-s}-(n+1)^{-s})$ on the initial half-plane.

Differentiation on $\Re s>1$ and the Euler product therefore give

$$
J'(s)=1-\zeta(s)-\frac{\zeta'(s)}{\zeta(s)}
 -\sum_{p,\,j\ge2}\frac{\log p}{p^{js}}+A(s),
\tag{5}
$$

where $A$ is holomorphic on $\Re s>0$. The prime-power sum converges normally for $\Re s>1/2$. The residues of $-\zeta$ and $-\zeta'/\zeta$ at one cancel. The other poles of (5) in that half-plane are nonreal zeros, with residue minus their multiplicity. For the reality assertion, the alternating eta series is strictly positive on $0<s<1$ and $1-2^{1-s}\ne0$ there. This derives the needed continuation directly from the integer samples.

### Choose one pole using a finite disk

Fix $\sigma$ as in (1). Choose an integer $t\ge1$ and let $a=(t+1)^2$, $b=a+2$, $u=t(t+1)$. Take $t$ large enough that

$$
t^2\log\frac{b}{a-\beta_0}>2+\sigma.
\tag{6}
$$

The left side tends to $2+\beta_0$. We also have $t^2\log(a/u)=t^2\log(1+1/t)<t$.

Consider the closed disk about $a$ of radius $a-\beta_0$. It is a compact subset of $\Re s>1/2$. If it contains a zeta zero, choose one of largest real part there. Otherwise take $\rho=\rho_0$. In either case write $\rho=\beta+i\tau$, $r=a-\beta>0$ and $s_0=a+i\tau$.

Then $r\le a-\beta_0$ and **the closed real-centered disk of radius $r$ is zero-free**. Indeed any zero $\nu$ in the first disk satisfies $\Re\nu\le\beta$ and $|a-\nu|>a-\Re\nu\ge r$ because its imaginary part is nonzero. Zeros outside the first disk are farther than $r$ as well. There exists $R>r$ below $a-1/2$ for which $J'$ is holomorphic on a neighborhood of the closed real-centered disk of radius $R$. Integrating there and dividing by $s(s+1)$ continues $M$ holomorphically on this disk. Thus

$$
 C_m(0):=[z^m]M(a-z)=O(R^{-m}).
\tag{7}
$$

The shifted disk may have several competing poles, including closer ones. Choose $r<r_1<a-1/2$ with no zeros on $|s_0-s|=r_1$. Multiply the shifted derivative $G(z)=-J'(s_0-z)$ by

$$
 Q(z)=\prod_{\substack{\nu\ne\rho,\ \zeta(\nu)=0\\|s_0-\nu|<r_1}}
           (z-(s_0-\nu)),
$$

using distinct zeros. This product is finite. Each logarithmic derivative pole is simple even for a multiple zero, so

$$
 Q(z)G(z)-\frac{m_\rho Q(r)}{r-z}
$$

is holomorphic on a neighborhood of $|z|\le r_1$. Here $m_\rho\ge1$ is the multiplicity and $Q(r)\ne0$. Cauchy's estimate yields

$$
 [z^k]QG=m_\rho Q(r)r^{-k-1}+O(r_1^{-k}),
 \qquad |[z^k]QG|\gg r^{-k}.
\tag{8}
$$

This works with the exact ordinate of a selected zero. No global supremum of real parts, phase perturbation or closest-pole uniqueness is required.

### Direct domination by unweighted negative mass

For $m\ge0$ put $v_m(n)=(\log n)^m/(m!\,n^{a+2})$ and let $C_m(\tau)=[z^m]M(s_0-z)$. The convergent Dirichlet series at $s_0$ gives

$$
 C_m(\tau)=\sum_{n\ge2} U_n v_m(n)n^{-i\tau}.
$$

The elementary exponential bound gives $0\le v_m(n)\le b^{-m}$. For either frequency $0$ or $\tau$, the absolute tail above $X$ is at most

$$
 C u^{-m}\sum_{n>X}n^{-a+u}
 = C u^{-m}\sum_{n>X}n^{-t-1}
 \le (C/t)X^{-t}u^{-m}.
\tag{9}
$$

The truncated modulus is bounded by the sum of absolute values. Using $|U_n|=U_n+2(U_n)_-$, (7) and (9) gives

$$
 |C_m(\tau)|\le C'\big(R^{-m}+X^{-t}u^{-m}\big)+2b^{-m}W(X).
\tag{10}
$$

This is where the phase choice disappears. The real-center sum is signed and small by (7). The remaining nonnegative contribution is controlled by one unweighted integer sum.

Put $P(z)=(s_0-z)(s_0+1-z)$, $A_1=QP'$ and $A_2=QP$. On a neighborhood of zero,

$$
 QG=A_1(z)M(s_0-z)+A_2(z)\frac{d}{dz}M(s_0-z).
$$

For $k$ exceeding both fixed polynomial degrees, its coefficient is the sum of $(A_1)_j C_{k-j}(\tau)$ and $(A_2)_j(k-j+1)C_{k-j+1}(\tau)$ over their respective finite supports. Applying (10) to these coefficients all at once and absorbing the fixed shifts into the constant, (8) gives

$$
 r^{-k}\ll (k+1)\big(R^{-k}+X^{-t}u^{-k}+b^{-k}W(X)\big).
$$

There is no selection of a successful order in a block. This estimate uses fixed finite shifts internally. It does not assert that every individual shifted coefficient of $M$ is large.

Take $k=\lfloor t^2\log X\rfloor$. The ratios $(k+1)(r/R)^k$ and $(k+1)X^{-t}(r/u)^k$ tend to zero, the second by $t^2\log(a/u)<t$. Consequently

$$
 W(X)\gg\frac{(b/r)^k}{k+1}
 \gg\frac{X^{t^2\log(b/r)}}{\log X}
 \ge X^{2+\sigma}
$$

for every sufficiently large $X$, by the strict gap in (6). This proves (1).

### Relation to the frozen proof

The continuous proof in the freeze note gives the derivative term $-2^{1-s}/(s-1)$ and its normalized $\ell^2$ bound requires $b<a+3/2$. The derivative term $1-\zeta(s)$ in (5) comes from a different, discrete comparison. The present $b=a+2$ works because the proof uses a supremum bound on the weights.

The finite endpoint (2) can replace LocalizedMoments and MellinGrowth in the reverse receiver using (3). Equations (1) and (3) also imply $B(X)\ge X^{3+2\sigma}$ for each $\sigma$ in (1) and all sufficiently large $X$. No pointwise lower bound for a single $U_X$ is used. A single exceptionally large sample alone would not give this energy estimate near the critical line.

Alternatively, (1) supplies the frozen MellinGrowth interface directly. Since $|U_n-T(n)|\le Kn$, we have $\sum_{n\le X} T(n)_-\ge W(X)-O(X^2)\ge X^{2+\sigma}/2$ eventually. Cauchy–Schwarz gives $V(X)\ge X^{3+2\sigma}/4$, hence $V(X)\ge X^{4+\delta}$ for any fixed $0<\delta<2\sigma-1$ and all sufficiently large $X$.

The mixed sieve conjecture remains the explicit arithmetic input. The discrete continuation, finite pole cancellation, coefficient estimates and asymptotic comparison still require Lean proofs.
