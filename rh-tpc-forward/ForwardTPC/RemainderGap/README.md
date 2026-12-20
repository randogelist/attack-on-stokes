# RH and the shifted large-divisor remainder

**Pre-Lean source only.** The principal implication is open. No module in this archive has been compiled. The new files define the target as a proposition and take it as a hypothesis where needed.

The archive is an additive source overlay for [attack-on-stokes at 999460fc](https://github.com/randogelist/attack-on-stokes/tree/999460fcbb416413a1aef5a3f06d44bff26e39e2). The package is `rh-tpc-forward`. The intended Lean 4.33.0 work target is `+ForwardTPC.RemainderGap.main:leanArts`. This replaces the earlier standalone draft for the purpose of checking. Loading both would duplicate declarations.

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

The main equivalence in the draft is `rhRemainderGap_iff_sparse`. Under RH the remaining task is to find **one integer** $m\ge0$ such that for every $N$ some $X\ge N$ satisfies both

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

| Draft theorem | What it uses | What it gives |
| --- | --- | --- |
| `rhRemainderGap_iff_rational` | Definitions and monotone finite products | Unrestricted rational formulation |
| `rhRemainderGap_iff_sparse` | Same assumptions | Rational formulation at the two kinds of cutoffs |
| `cofinal_coeff_above` | Euler product and finite Abel identities | Arbitrarily late cube coefficients above each nonnegative level below $2C_2$ |
| `weightedTwins_of_rhGap` | RH, the open gap, `UpperMobiusTail`, `SignedRowUpper` | A fixed positive linear lower bound on weighted twins at arbitrarily large cutoffs |
| `tpc_of_rhGap_convergence_bv` | RH, the open gap, convergence of the coefficient to some real number and `FixedResidueBV` | Ordinary TPC |
| `rhRemainderGap_iff_dyadic` | The stronger full `SmallMainApprox` | Equivalent rational test restricted to powers of two |
| `rhRemainderGap_of_mixed` | The old CX and the implication from RH to the upper integrated prime estimate | The principal gap as a conditional consequence |

The one-sided argument keeps $T_K/2$ in the finite comparison with the reciprocal zeta product. The dyadic slope and finite Abel identity imply that the coefficients at $k^3$ exceed every level below $2C_2$ arbitrarily late. The terminal Abel term is included. An upper bound for the signed Möbius tail then prevents a fixed subsequent loss. An upper bound for the signed row error gives the small-divisor lower estimate at the actual saving cutoffs. The existing prime-power and harmonic-weight estimates transfer the surplus to actual twin starts.

Ordinary convergence of the coefficient implies the stated Möbius tail bound without identifying its limit. A fixed-residue consequence of Bombieri–Vinogradov supplies the progression bound, including the $X+2$ shift. These classical analytic inputs are explicit hypotheses in this draft. Their paper justification is given in [Quantitative.md](https://github.com/randogelist/attack-on-stokes/blob/999460fcbb416413a1aef5a3f06d44bff26e39e2/rh-tpc-forward/Quantitative.md). The optional uniform-row alternative is separate from the classical route. The root avoids the nonprincipal-character and reciprocal-mass dependency of the earlier forward build.

Under the full asymptotic $\mathrm{smallMain}(X)=2C_2X+o(X)$ the strict gap is equivalent to positive weighted mass of order $X$ along a subsequence. It implies ordinary TPC. Infinitude alone gives no such quantitative estimate by this argument.

## Checks and boundaries

The work is a static draft. The root requests axiom reports for its principal reductions. A finite exact-arithmetic cross-check examined $6\le X<128$ and found no exception in the 92 steps outside the stopping cases. This does not establish an unbounded sequence of successful tests, and is separate from native Lean verification.

The archive includes only new sources and this note. It contains no worker request, compiled files or caches.
