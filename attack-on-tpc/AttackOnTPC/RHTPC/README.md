# Analytic inputs for the mixed-sieve comparison

20 December 2026 · AttackOnTPC.RHTPC

The goal `ConditionalClosure` is the implication

$$
\mathrm{CX}_{\mathrm{mixed}}\ \Longrightarrow
(\mathrm{RH}\ \Longleftrightarrow\ \mathrm{TPC}),
$$

where TPC means unbounded twin prime starts. The definition of
[the arithmetic conjecture](Spine/Definitions.lean) is unchanged.
The following are sufficient analytic inputs to
[conditionalClosure_of_rates](main.lean). Each is a proposition
passed explicitly to a theorem. Their proofs remain open in Lean. The [original freeze](RH_TPC_CX_FREEZE.md) records the arithmetic definitions and motivation.

| Requested statement | Sufficient inputs | Lean implication |
|---|---|---|
| `IntegratedEstimate` | Integrated explicit formula and Hadamard mass identity | [integratedEstimate_of_hadamard](Spine/HadamardMass.lean) |
| `DeficitTest` | Separated growth rates at two fixed frequencies | [deficitTest_of_rates](Spine/MellinRates.lean) |
| `AbelWindows` | One-sided signed row test on arbitrarily late finite sums | [abelWindows_of_signed](Spine/SignedAbel.lean) |

[The previous reduction](RH_TPC_Analytic_Reductions.md) defines the integer
discrepancy $U_n$, the integrated von Mangoldt sum $F(n)$, the small
divisor main term $A_k$ and its signed row error $E_k$.

## Where the estimates enter

The two forward inputs about zeros share a proof on paper via the
partial fractions of $-\zeta'/\zeta$. The reverse argument also uses
the zeta logarithmic derivative, this time to locate the poles after
two discrete summations by parts. The separate distribution theorem
on the progression side is Bombieri–Vinogradov. The deductions below
explain the analytic steps that remain outside these implications.

The mixed sieve conjecture is used only downstream. In the forward
direction the integrated estimate controls the rank discrepancy, and
the finite windows force a small-divisor surplus. In the reverse direction
the deficit test contradicts the upper bound at large twin starts.
No estimate below assumes the mixed sieve conjecture.

## Integrated estimate

[IntegratedZeros](Spine/IntegratedZeros.lean) counts each nontrivial zero
$\rho$ with its order of vanishing. The two open inputs are

$$
F(n)-\frac{n^2}2+
 \sum_\rho\frac{n^{1+\rho}}{\rho(\rho+1)}=O(n),
\qquad
\sum_\rho\frac{1}{\rho(1-\rho)}=2+\gamma-\log(4\pi).
$$

The second input includes convergence. Under RH its terms equal
$|\rho|^{-2}$, so it controls the absolute sum in the first identity
by comparison with $n^{3/2}|\rho|^{-2}$.

The numerical step is independent of the zero identities. For $x\ge0$,
use $y=1/(2x+2)$ in $2y\le\log((1+y)/(1-y))$. This gives

$$
(x+1)^{-1}\le\log(x+3/2)-\log(x+1/2),
$$

so $H_n-\log(n+1/2)$ decreases. Compare $n=1000$ to $n=10$ and
use $\log(1+1/2000)\le 1/2000$ to obtain

$$
\gamma<7381/2520-\log(21/2)+1/2000.
$$

The first four terms of the series for $\operatorname{arctanh}(1/3)$,
$\pi>3.14$ and $\log y\le y-1$ at $y=128/(42\pi)$ give
$\log(42\pi)>4.88$. Hence $2+\gamma-\log(4\pi)<1/20$.
The difference $1/16-1/20=1/80$ absorbs the linear remainder.

### A common source for both identities on paper

A single partial-fraction expansion suffices. The following derivation
avoids a contour shift. Write $h(s)=-\zeta'(s)/\zeta(s)$ in this
paragraph only. The canonical product for $(s-1)\zeta(s)$ gives

$$
h(s)=h(0)+\sum_r \epsilon_r\left(\frac1{s-r}+\frac1r\right).
$$

The term $r=1$ has sign $+1$. The nontrivial zeros with multiplicity
and the trivial zeros $-2j$, $j\ge1$, have sign $-1$. Indeed the entire
function $(s-1)\zeta(s)$ has order one. Its genus-one product gives
the stated differences of logarithmic derivatives at $s$ and $0$.
The sum converges normally away from the listed points by
$\sum_r |r|^{-2}<\infty$.

First subtract $1/(s-1)$ and let $s\to1$. The Laurent expansion at
one gives $-\gamma$ on the left. The functional equation gives
$h(0)=-\log(2\pi)$. The paired alternating harmonic series gives
$\sum_{j\ge1}((2j+1)^{-1}-(2j)^{-1})=\log 2-1$. Thus, with
$M=\sum_\rho (\rho(1-\rho))^{-1}$,

$$
-\gamma=-\log(2\pi)+1-M-(\log 2-1).
$$

This gives the stated Hadamard mass with absolute convergence.

Next divide the same expansion by $s(s+1)$. For real $s>1$ and
$x\ge1$ put

$$
G(x)=h(0)(x-1)+\sum_r\epsilon_r\,\frac{x^{1+r}-1}{r(r+1)}.
$$

There is no term at $r=0$ or $r=-1$. The series is locally uniformly
convergent, and the sum of absolute values is $O(x^2)$ by
$\Re r\le1$ and $\sum_r |r(r+1)|^{-1}<\infty$. Termwise integration is
therefore valid for $s>1$. The key identity is

$$
\int_1^\infty \frac{x^{1+r}-1}{r(r+1)}\,x^{-s-2}\,dx
=\frac{1/(s-r)-1/(s+1)}{r(r+1)}
=\frac{1/(s-r)+1/r}{s(s+1)}.
$$

On the prime side $F(x)=\sum_{n\le x}(x-n)\Lambda(n)$ is continuous,
including at integers. Each term has transform
$\Lambda(n)n^{-s}/(s(s+1))$. The absolutely convergent von Mangoldt
series gives

$$
\int_1^\infty F(x)x^{-s-2}\,dx=\frac{h(s)}{s(s+1)}
=\int_1^\infty G(x)x^{-s-2}\,dx.
$$

Only $s=2,3,\ldots$ is needed. Under $y=1/x$ this says that the
integrable function $y^2(F(1/y)-G(1/y))$ on $(0,1]$ has zero integral
against every monomial. Integrability follows already from
$F(x)=O(x^2\log(2x))$. Polynomial approximation on $[0,1]$ gives
zero integral against every continuous test function. Continuity on
$(0,1]$ then forces pointwise equality there, by testing the real and
imaginary parts on small intervals. Thus $F=G$ for every $x\ge1$.

The $r=1$ term is $(x^2-1)/2$. The trivial zeros and the constant
parts of the nontrivial zero terms contribute $O(1)$. Only $h(0)(x-1)$
needs a linear allowance. This proves the required integrated formula
on paper. The product expansion and this moment argument are **outside
the Lean implication**.

## Reverse implication from two frequencies

Put $W(X)=\sum_{n=2}^X(-U_n)_+$. For $t\ge1$ integral, $u>0$ and
$b=u+t+4$, define

$$
w_m(n)=\frac{(b\log n)^m}{m!\,n^b},\qquad
P_m(\tau)=\sum_{n\ge2}U_n w_m(n)n^{-i\tau}.
$$

The [growth rate condition](Spine/MellinRates.lean) sets
$b=(t+2)^2+2$ and $u=(t+1)(t+2)$. Under failure of RH it asks for
fixed $t,\tau,L,G,D$ with $1\le L<G$, $D>0$ and $t^2\log L>5/2$
such that

$$
\begin{aligned}
|P_m(0)|&\le D L^m &&\text{for all }m,\\
\max_{m\le k}|P_m(\tau)|&\ge G^k &&\text{for every sufficiently large }k.
\end{aligned}
$$

The [intermediate coefficient condition](Spine/MellinCoefficients.lean) asks, under
failure of RH, for fixed $t,u,c,A,\tau$ with $c,A>0$ and

$$
 c\log A>5/2,\qquad c\log\frac{b}{uA}<t,
$$

such that for every sufficiently large integer $k$ there exists $m\le k$
with

$$
|P_m(0)|\le A^k,\qquad |P_m(\tau)|>2A^k.
$$

This formulation has no test cutoff $X$. It retains the quantifier
**every sufficiently large order**. A sparse subsequence would leave
uncontrolled intervals of possible twin starts.

To pass from the growth rates to the intermediate condition, choose
$L<A<G$ and $c=t^2$. The real coefficients through order $k$ are
bounded by $D L^k\le A^k$ eventually, and $G^k>2A^k$ eventually.
The remaining exponent inequality follows from

$$
t^2\log(b/u)\le t^2(t+4)/u\le t+1,
\qquad t^2\log A>5/2.
$$

### Why these coefficients suffice

For $x\ge0$, the inequality $x^m/m!\le e^x$ gives $0\le w_m(n)\le1$. The same
inequality at $u\log n$ gives $n^2 w_m(n)\le (b/u)^m n^{-t-2}$.
The elementary count bound $|U_n|\ll n^2$ proves absolute convergence.
For fixed $k,m$ the strict gap therefore persists with margin $A^k$
for arbitrarily large common truncations $Y$. By the triangle inequality,

$$
\begin{aligned}
A^k
&\le \left|\sum_{n=2}^Y U_n w_m(n)n^{-i\tau}\right|
       -\sum_{n=2}^Y U_n w_m(n)\\
&\le 2\sum_{n=2}^Y (-U_n)_+w_m(n)\\
&\le 2\left(W(X)+\zeta(2)(b/u)^k X^{-t}\right)
\quad(2\le X\le Y).
\end{aligned}
$$

The final tail uses only $(-U_n)_+\le n^2$, immediate from
$\pi(n)\le n$. Taking $k=\lfloor c\log X\rfloor$ makes the tail
$o(A^k)$ and leaves $W(X)\ge X^{5/2+\delta}$ for some $\delta>0$
eventually. [PacketCutoff](Spine/PacketCutoff.lean) reduces this to
[DeficitGrowth](Spine/DeficitGrowth.lean), which absorbs the harmonic
factor and proves the precise test.

### Derivation of the open growth rates on paper

Use the discrete continuation of $J'(s)$ in section 3 of the previous
reduction, where $M(s)=\sum_{n\ge2}U_n n^{-s-2}$ and $J(s)=s(s+1)M(s)$.
The identity of coefficients is

$$
P_m(\tau)=b^m[z^m]M(a+i\tau-z),\qquad a=b-2.
$$

Termwise expansion is justified on a small closed disk about $a+i\tau$
by $\sum_{n\ge2}|U_n|n^{-a-2+\epsilon}<\infty$ for $0<\epsilon<a-1$.

If RH fails, the functional equation supplies a zero with real part $\beta_0>1/2$. Here use
$a=(t+2)^2$, $b=a+2$, $u=(t+1)(t+2)$ and $c=t^2$.
This change from the previous choice of center pays for the summable
$n^{-2}$ tail. Take $t$ large enough that
$c\log(b/(a-\beta_0))>5/2$, possible since the limit is $2+\beta_0$.
The disk selection and finite pole cancellation in section 3 yield
$r=a-\beta\le a-\beta_0$, $\rho=\beta+i\tau$ and $R>r$. In particular

$$
 |[z^m]M(a-z)|\ll R^{-m},\qquad
 |[z^{k-1}]Q(z)(-J'(a+i\tau-z))|\gg r^{-k}.
$$

Here $Q$ cancels the other finitely many poles inside a slightly larger
shifted disk. Its degree is fixed. Write
$L(z)=(a+i\tau-z)(a+1+i\tau-z)$. The second coefficient is a fixed
linear combination of coefficients of $M(a+i\tau-z)$ and its derivative,
with multiplier polynomials $QL'$ and $QL$. Taking order $k-1$ ensures
all the indices of $M$ are between $k-d$ and $k$ for a fixed $d$.
Each scalar multiplier is $O(k)$. Hence for some $m$ in this interval

$$
|P_m(\tau)|\gg (b/r)^k/k,\qquad |P_m(0)|\ll (b/R)^k.
$$

Choose $L<G<b/r$ both sufficiently close to $b/r$ that $L>b/R$
and $t^2\log L>5/2$. Then a constant $D$ bounds the full real
sequence by $DL^m$ using the real-center estimate at every order.
The shifted lower bound exceeds $G^k$ eventually, because
$(b/(rG))^k/k\to\infty$. This proves the claimed rates on paper
given the preceding continuation and pole estimates. The meromorphic
continuation, disk argument and coefficient extraction remain to be
formalized.

### A second choice of frequency needing only three orders

The definition allows a fixed real $\tau$ independent of $k$.
It need not be exactly the ordinate of the selected zero.
Keep the zero-free real disk of radius $R$ and perturb $\tau$ slightly.
The shifted center still has a zero at distance less than $R$ and
less than $a-1/2$. Only finitely many distinct zeros compete for the
nearest point in a sufficiently small closed neighborhood of centers.
For any two such points, the difference of the squared distances is
affine in the ordinate. It cannot be identically zero, since two points
at the same height and the same distance from the vertical line
$\Re s=a>1$ must coincide if both are to its left. Avoid the finitely
many ties.

The nearest pole is now unique. Its distance $d$ can be kept close
enough to or below $r$ that $t^2\log(b/d)>5/2$. Subtracting its
principal part from $-J'(a+i\tau-z)$ leaves a holomorphic function
on a larger disk. The coefficient of the pole has modulus exactly
its positive multiplicity times $d^{-k}$ at order $k-1$.
Cauchy's bound makes the remainder exponentially smaller. The
preceding computation now uses $Q=1$ and only the orders
$k-2,k-1,k$ of $M$. A nonreal displacement of the pole changes the
phase but leaves its modulus unchanged. This gives another paper
route to the same growth condition, with $d$ in place of $r$.

## Forward implication from a one-sided row bound

For $s>0$ let $F_s=\sum_{d\ {\rm odd}}\mu(d)/(\varphi(d)d^s)$,
$Z_s=1/\zeta(1+s)$ and $T_s=1-2^{-1-s}$. Here $F_s$ is unrelated
to the integrated von Mangoldt function above. The finite Euler
comparisons give

$$
\frac{75}{128} Z_s\le T_s F_s\le Z_s.
$$

The factor $75/128$ follows from the telescoping product
$\prod_{j\ge2}(1-j^{-2})=1/2$ after excluding $j=3,5$, which
cannot equal $p-1$ for odd primes. Absolute convergence for fixed
$s>0$ follows from $d\le\varphi(d)\tau(d)$, where $\tau(d)$ counts
divisors. The residue at one gives $Z_s/s\to1$. In particular
$F_s\ge(149/128)s$ for all sufficiently small $s>0$.

### Why the margin holds at every small shift

Put $U_p(s)=1-p^{-s}/(p-1)$ and $V_p(s)=1-p^{-1-s}$. For $0<s\le t$
and every odd prime,

$$
U_p(t)V_p(s)-U_p(s)V_p(t)
=\frac{p^{-s}-p^{-t}}{p(p-1)}\ge0.
$$

Multiplying and passing to the limit gives
$T_s F_s Z_{2s}\le T_{2s}F_{2s} Z_s$ at $t=2s$. Since
$T_s Z_{2s}/(T_{2s}Z_s)\to2>297/149$, we get

$$
\frac{F_{2s}-F_s}{s}>
\left(\frac{297}{149}-1\right)\frac{149}{128}=\frac{37}{32}.
$$

[EventualSlope](Spine/EventualSlope.lean) proves the resulting strict
inequality for every sufficiently late common truncation at each
sufficiently small shift. This strengthens the earlier dyadic argument,
which gave arbitrarily small successful shifts.

### Finite boundary term

Write $F_{s,K}$ for the truncation at $K$ and
$g_s(k)=(k^{-s}-k^{-2s})/(s\log k)$, $v_s(k)=g_s(k)-g_s(k+1)$.
[AbelCoefficient](Spine/AbelCoefficient.lean) gives exactly

$$
L_K+g_s(K+1)A_K=(F_{2s,K}-F_{s,K})/s,\qquad
L_K=\sum_{k=2}^K v_s(k) A_k .
$$

Choose $M$ beyond which the right side exceeds $37/32$. For $K\ge M$,
inductively $L_K+g_s(K+1)A_M\ge37/32$. When $A_K\le A_M$, the identity
implies the inequality directly. Otherwise use the preceding inequality
and the increment $v_s(K)(A_K-A_M)\ge0$. Since $g_s(K+1)\to0$,
$L_K\ge73/64$ eventually. This argument never assumes convergence of
the unsmoothed $A_K$.

The open input [SignedAbelTest](Spine/SignedAbel.lean) asks for some
fixed $\delta>0$ and arbitrarily small $s>0$ such that at arbitrarily
large $K$,

$$
\sum_{k=2}^K v_s(k) E_k\le 1/16-\delta.
$$

The two quantifiers are nested. For any prescribed start $N$, the
fixed prefixes before $N$ vanish as $s\downarrow0$. Choose $s$ so the
main prefix is below $1/64$ and the error prefix is above $-\delta$.
Then choose a successful $K$ sufficiently late for the main bound.
The window $[N,K]$ has main sum at least $9/8$ and signed error at
most $1/16$, exactly the requested bounds.

An independent sufficient route is [CubeBV](Spine/RowLimit.lean).
At $X=k^3$ it requires

$$
(\log k)\sum_{\substack{d\le k\\d\ \mathrm{odd}}}
 \left|\sum_{\substack{1\le n\le X\\d\mid n+2}}\Lambda(n)
             -\frac{X}{\varphi(d)}\right|=o(X).
$$

This follows on paper from Bombieri–Vinogradov with a logarithmic
saving of order two, since $X^{1/3}\le X^{1/2}/(\log X)^B$ eventually
for each fixed $B$ and $(-2,d)=1$. Lean handles the removal of the
prime powers and the prime 2, the row limit, and the subsequent
finite-window proof. [signedAbelTest_of_upper](Spine/SignedAbel.lean)
also shows that any eventual signed upper bound $E_k\le\eta$ with
$0\le\eta<1/16$ gives the signed test. Bombieri–Vinogradov itself is still external.
