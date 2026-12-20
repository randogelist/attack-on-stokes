# RH and the shifted large-divisor remainder

The principal implication remains open. The [first native check](https://github.com/randogelist/test/actions/runs/50612586841/job/156172143337) passed for the [original eleven modules](https://github.com/randogelist/attack-on-stokes/commit/1cbb14405debd5a4b769c0a98f2d1f5e36c25c6d), with only the three standard Lean axioms in the eighteen reports. The [extended check](https://github.com/randogelist/test/actions/runs/50613002525/job/156173440227) passed for [Harmonic and Joint](https://github.com/randogelist/attack-on-stokes/commit/cc7617dfec1b5016417fc004409830c4c8b13078), including all thirty axiom reports.

The target is `+ForwardTPC.RemainderGap.main:leanArts` in the Lean 4.33.0 package `rh-tpc-forward`. All open implications and estimates are explicit proof arguments.

## Principal target

In the namespace `AttackOnTPC.RHTPC`, the proposition `RHRemainderGap` says

$$
\mathrm{RH}\quad\Longrightarrow\quad
\liminf_{X\to\infty}\frac{R(X)}{X}<\mathfrak S_2,
\qquad
\mathfrak S_2=2C_2=\lim_{X\to\infty}T_X.
$$

Here $T_X=2\prod_{3\le p\le X,\ p\text{ prime}}(1-(p-1)^{-2})$. The initial factor 2 is included once. The limit inferior uses extended reals, and division takes place in the reals before casting. The value at zero is irrelevant. The imported arithmetic functions keep the strict boundary $d^3>X+2$ and the harmonic block $h(n)=H_{n^2}-H_n$.

## Exact arithmetic reduction

The main equivalence is `rhRemainderGap_iff_sparse`. Under RH the remaining task is to find **one integer** $m\ge0$ such that for every $N$ some $X\ge N$ satisfies both

$$
R(X)\le \left(T_X-\frac1{m+1}\right)X
$$

and

$$
X+1\text{ is prime}\quad\text{or}\quad
\exists d\in[1,X+3],\ d^3=X+3,\ \mu(d)<0 .
$$

Every fixed test is rational. The margin cannot shrink as $X$ increases. This reformulation requires no asymptotic formula, distribution assumption, or mixed-sieve comparison.

To see the restriction, consider the step from $X$ to $X+1$. If there is no new prime, the outer sum and $T_X$ have the same prime set at both cutoffs. The only divisors removed have $d^3=X+3$. When their Möbius values are nonnegative, dropping them cannot increase $R$, since all harmonic blocks are nonnegative. For $X\ge6$ the slope on the right is nonnegative by $T_X\ge75/64$. Carry a successful test up to the first possible loss. The existence of a later prime ensures this process stops. The reverse implication just forgets the restriction.

For example, the step from 24 to 25 admits no prime, yet removing $d=3$ increases $R$ by $h(3)(h(7)+h(13)+h(19))>0$. This explains the second stopping case.

## The implication to TPC

| Theorem | What it uses | What it gives |
| --- | --- | --- |
| `rhRemainderGap_iff_rational` | Definitions and monotone finite products | Unrestricted rational formulation |
| `rhRemainderGap_iff_sparse` | Same assumptions | Rational formulation at the two kinds of cutoffs |
| `cofinal_coeff_above` | Euler product and finite Abel identities | Arbitrarily late cube coefficients above each nonnegative level below $2C_2$ |
| `weightedTwins_of_rhGap` | RH, the open gap, `UpperMobiusTail`, `SignedRowUpper` | A fixed positive linear lower bound on weighted twins at arbitrarily large cutoffs |
| `tpc_of_rhGap_convergence_bv` | RH, the open gap, convergence of the coefficient to some real number and `FixedResidueBV` | Ordinary TPC |
| `rhRemainderGap_iff_dyadic` | The stronger full `SmallMainApprox` | Equivalent rational test restricted to powers of two |
| `rhRemainderGap_of_mixed` | The old CX and the implication from RH to the upper integrated prime estimate | The principal gap as a conditional consequence |

The one-sided argument keeps $T_K/2$ in the finite comparison with the reciprocal zeta product. The dyadic slope and finite Abel identity imply that the coefficients at $k^3$ exceed every level below $2C_2$ arbitrarily late. The terminal Abel term is included. An upper bound for the signed Möbius tail then prevents a fixed subsequent loss. An upper bound for the signed row error gives the small-divisor lower estimate at the actual saving cutoffs. The existing prime-power and harmonic-weight estimates transfer the surplus to actual twin starts.

Ordinary convergence of the coefficient implies the stated Möbius tail bound without identifying its limit. A fixed-residue consequence of Bombieri–Vinogradov supplies the progression bound, including the $X+2$ shift. These classical analytic inputs are explicit hypotheses here. Their paper justification is given in [Quantitative.md](https://github.com/randogelist/attack-on-stokes/blob/999460fcbb416413a1aef5a3f06d44bff26e39e2/rh-tpc-forward/Quantitative.md). The optional uniform-row alternative is separate from the classical route. The root avoids the nonprincipal-character and reciprocal-mass dependency of the earlier forward build.

Under the full asymptotic $\mathrm{smallMain}(X)=2C_2X+o(X)$ the strict gap is equivalent to positive weighted mass of order $X$ along a subsequence. It implies ordinary TPC. Infinitude alone gives no such quantitative estimate by this argument.

## Direct rational comparison

Set $M=(X+2)^4$ and $w_X(n)=H_{Mn}-H_M$. Define $A_\mathbb Q(X)$ by replacing both logarithms in $\mathrm{smallMain}$ with $w_X$. Keep $R$ unchanged. For $1\le n\le X+2$ one has $0\le \log n-w_X(n)\le 1/M$. The product error is at most $2(X+2)/M$ for each of at most $(X+2)^2$ summands. Thus $|A_\mathbb Q(X)-\mathrm{smallMain}(X)|\le 2$ uniformly, including the contribution at $d=1$.

The direct test is

$$
\exists m\in\mathbb N\;\forall N\;\exists X\ge N,\qquad
R(X)+\frac{X}{m+1}\le A_\mathbb Q(X).
$$

A fixed linear saving absorbs the bounded additive error in either direction. The harmonic large-divisor error and proper prime powers contribute $o(X)$. Hence the test is equivalent to cofinal positive linear twin mass and implies TPC. Its use as a replacement for the **constant** threshold $2C_2$ in both directions still requires `SmallMainApprox`. There is no proof here that RH yields either test.

## Selecting the same cubes

Choose $0\le a<2C_2$ and $b<a$. At every sufficiently large cube $X=k^3$ for which $\mathrm{mainCoeff}(X)>a$, ask only for

$$
R(X)+\mathrm{signedRowError}(X)\le bX.
$$

There are arbitrarily late eligible cubes by the Euler and Abel argument. At every such cube the exact identity for the small sum gives $\mathrm{smallMain}(X)-R(X)>(a-b)X$. Every slope $c<a-b$ therefore holds for the weighted twin mass at arbitrarily late cubes.

Under the mixed comparison, subquartic energy and a one-sided signed row estimate provide this bound for every $b>1$. For every $0<c<2C_2-1$ choose $1<b<a-c$ and $a<2C_2$. With $P(X)$ counting twin starts $3\le p\le X$, the resulting conclusion is

$$
\forall N\;\exists k\ge N,\quad X=k^3,\qquad
P(X)\log^2(X+2)\ge cX.
$$

This cofinal conclusion needs no estimate for the Möbius tail. The RH application keeps the upper integrated prime estimate from RH and fixed-residue BV explicit. The original strict liminf gap alone does not ensure that its witnessing cutoffs coincide with the large-coefficient cubes.

## What the gap means for the count

Let $P(X)$ count the lower members of twin pairs from 3 to $X$, let $L=\log(X+2)$ and let $W(X)$ denote twin mass. Splitting at $\sqrt{X+2}$ gives

$$
W(X) \le P(X)L^2 \le 4W(X) + \sqrt{X+2}\,L^2 .
$$

Indeed each late start and its partner have logarithm at least $L/2$. The last term is $o(X)$. Thus the rational comparison is equivalent to

$$
\exists c>0\;\forall N\;\exists X\ge N,\quad cX\le P(X)\log^2(X+2).
$$

The same equivalence holds for the original constant gap given `SmallMainApprox`. The conclusion is quantitative. Ordinary TPC alone supplies no such rate in this proof.

For each fixed $c>0$, if $\liminf R(X)/X<2C_2-c$, the one-sided tail and row estimates give the displayed inequality with that very $c$. The strict slack pays for the two analytic errors, the harmonic approximation and the proper prime powers. The factor four above is needed only for the converse from counts to positive mass.

## A single rational sequence for the forward implication

The [counting check](https://github.com/randogelist/test/actions/runs/50613267260/job/156174300804) passed for [the count transfer](https://github.com/randogelist/attack-on-stokes/commit/96e3f73ffdf5ec06d58268917169b56a20f97dbd). The limit formulation uses the same count with the rational sequence
$$
D_X=\frac{A_{\mathbb Q}(X)-R(X)}{X},\qquad X\ge 1 .
$$

Since the shifted von Mangoldt mass is nonnegative, the estimates above imply $D_X\ge-o(1)$. Thus failure to tend to zero is equivalent to a fixed positive saving on an unbounded sequence. This is equivalent to the quantitative count condition and implies ordinary TPC. The open input to `rhToTPC_of_nonvanishing` is precisely
$$
\mathrm{RH}\ \Longrightarrow\ \neg(D_X\to0).
$$
No estimate for primes in progressions occurs in this implication from the open input to TPC. To identify the open input with the original gap use `SmallMainApprox`. With that estimate one has $D_X=2C_2-R(X)/X+o(1)$ and the only limit one must exclude for $R(X)/X$ is $2C_2$.
