# RH and the twin prime conjecture

**CX freeze and pre-Lean draft · 20 December 2026 · main**

The single proposed arithmetic conjecture is `CX_RH_TPC_MIXED_SIEVE`. The mathematical target is

$$
\mathrm{CX}_{\rm mixed}\ \Longrightarrow\
\bigl(\mathrm{RH}\ \longleftrightarrow\ \mathrm{TPC}\bigr).
$$

TPC means $\forall N\ \exists p\ge N$ with $p,p+2$ prime. The right side in the code is the repository's existing `AttackOnTPC.TwinPrimeConjecture`. The left side of the equivalence is Mathlib's `_root_.RiemannHypothesis`.

**Evidence.** This is a source candidate. The code defines `ConditionalClosure` as the target proposition. The proof term `conditionalClosure_of_bounds` still requires four analytic proofs. This note gives the paper reduction, including a discrete version of the moment argument. Native verification is a separate step.

## 1. Frozen arithmetic input

Set $H_n=\sum_{i=1}^n1/i$, $h(n)=H_{n^2}-H_n$, $C(n)=\sum_{m=2}^n1/h(m)$ and $a_k=\min\{n\ge2:C(n)\ge k\}$. With the first prime $p_1=2$, put

$$
D_k=\sum_{i=1}^k(p_i-a_i),\qquad
B(X)=\sum_{m=2}^X (D_{\pi(m)})_-^2,\qquad v_-=\max(0,-v).
$$

For integer $X$, write $P_X=\prod_{q^3\le X+2,\ q\ {\rm prime}}q$. In both outer sums below $p$ runs over primes.

$$
\begin{aligned}
S(X)&=\sum_{\substack{2<p\le X\\(p+2,P_X)=1}} B(p),\\
R(X)&=\sum_{2<p\le X} h(p)
 \sum_{\substack{d\mid p+2\\d^3>X+2}}\mu(d)h(d).
\end{aligned}
$$

The sole CX is the following inequality for **every sufficiently large natural $X$**.

$$
\boxed{S(X)+X^3R(X)\ \le\ X^4+\tfrac12 B(X).}
$$

```lean
def CX_RH_TPC_MIXED_SIEVE : Prop :=
  ∀ᶠ X : ℕ in atTop,
    S X + (X : ℝ)^3 * R X ≤ (X : ℝ)^4 + B X / 2
```

The cube boundary belongs to the small divisors. The signed remainder has no absolute value in CX. Survivors may include semiprimes. All comparisons in CX use finite rational quantities embedded in the reals. The source passes CX as an argument and declares no new axiom. Proving CX is outside this freeze. It is a strong sufficient hypothesis, and no implication from the ordinary prime number theorem to CX is claimed.

## 2. Analytic obligations and their use

Define the purely logarithmic sums

$$
L(m)=\sum_{j=2}^m\frac1{\log j},\qquad
T(n)=\sum_{m=2}^n(L(m)-\pi(m)),\qquad
V(X)=\sum_{n=2}^X T(n)_-^2.
$$

| Proof parameter of `conditionalClosure_of_bounds` | Precise content | Used for |
|---|---|---|
| `ExplicitMargin` | On RH, some $c>0$ gives $c n^{3/2}\le (\log n) T(n)$ eventually | Forward |
| `LocalizedMoments` | Off RH, the fixed family in Section 4 satisfies the moment lower bound at every large cutoff | Reverse |
| `MobiusMain` | The signed small-divisor coefficient tends to some limit $>1$ | Forward |
| `MeanAP` | The sum of absolute prime-row errors through the cube cutoff, times $\log(X+2)$, is $o(X)$ | Forward |

These are four missing Lean proofs. They are separate from the proposed arithmetic assumption. The alternative interface `AnalyticEstimates` uses the consequences `RHMargin` and `MellinGrowth` for the first two rows. A proof of either interface would supply the analytic argument of the main theorem. The two interfaces are alternatives.

## 3. Finite comparison and the two directions

The logarithmic increment from $m-1$ to $m$ is at least $1/m$. Comparing each reciprocal with its integral also gives $0\le\log m-h(m)\le1/m$. Hence $\log(m-1)\le h(m)\le\log m$ for $m\ge3$. The reciprocal bounds telescope to

$$
L(m)\le C(m)\le h(2)^{-1}+L(m)-(\log m)^{-1}\qquad(m\ge2).
$$

Write $U_n=\sum_{m=2}^n(\lfloor C(m)\rfloor-\pi(m))$ and $K=1+h(2)^{-1}$. Then $|T(n)-U_n|\le Kn$. Counting pairs of ranks and cutoffs for each of $a_i,p_i$ gives

$$
D_{\pi(n)}\le U_n\le D_{\lfloor C(n)\rfloor},\qquad
V(X)\le 2 B(X)+2K^2 X^3.
$$

The first pair follows by maximizing $k(n+1)-\sum_{i\le k}b_i$ at the count of $b_i\le n$ for each sequence. For the energy bound use $T(n)_-\le (U_n)_-+Kn$.

**Forward.** On RH the explicit margin gives $T(n)\ge Kn$ eventually. Thus $U_n\ge0$. At sufficiently large first crossings, $\lfloor C(a_k)\rfloor=k$ because the increments are at most one. Hence $D_k\ge0$ eventually and $B$ is bounded. From $S\ge0$ and CX we get $R(X)\le (1+\varepsilon)X$ eventually for any $\varepsilon>0$.

For odd $d$ with $d^3\le X+2$ put $A_d(X)=\sum_{2<p\le X,\ d\mid p+2}\log p$. The coefficient and the error before logarithmic weighting are

$$
M_X=-\sum_d \frac{\mu(d)\log d}{\varphi(d)},\qquad
F_X=\sum_d|A_d(X)-X/\varphi(d)|.
$$

The identity $\Lambda(p+2)=-\sum_{d\mid p+2}\mu(d)\log d$ gives a small-divisor contribution at least $M_X X-\log(X+2)F_X$. The large-divisor sum enters with a minus sign. Its log-weight version differs from $R(X)$ by $o(X)$, using $|\log m-h(m)|\le 1/m$, $d^3>X+2$, $p+2\ge d$ and the elementary divisor count. The nonprime arguments of $\Lambda(p+2)$ contribute $o(X)$ by the Chebyshev bound on $\psi-\theta$.

If $M_X\to L_*>1$, choose $\varepsilon=(L_*-1)/6$. Eventually $M_X\ge1+5\varepsilon$. Four allowances of $\varepsilon X$ cover the progression error, the excess of $R$ over $X$, the weight replacement and the prime powers. Therefore

$$
\sum_{\substack{2<p\le X\\p,\ p+2\ {\rm prime}}}\log p\log(p+2)\ge\varepsilon X.
$$

Finitely many twin starts would make the left side eventually constant.

**Reverse.** At a twin start $X=p\ge3$, the last summand of $S(X)$ equals $B(X)$. Under CX this gives
$B(X)\le 2(X^4+X^3|R(X)|)$. The unconditional finite bound $|R(X)|\le (X+2)H_{(X+2)^2}^3$ implies $V(X)\ll X^4\log^3 X$ there. Consequently $V(X)<X^{4+\delta}$ for each fixed $\delta>0$ at every sufficiently large twin start. The next section gives the opposite inequality off RH at every sufficiently large integer. Cofinality of twins suffices for a contradiction.

## 4. A discrete moment proof for the reverse direction

For $t\ge1$ integral, put $a=(t+1)^2$, $k=\lfloor t^2\log X\rfloor$ and $w_m(n)=(\log n)^m/n^{a+2}$. The precise `LocalizedMoments` statement under failure of RH fixes $t\ge1$, $\tau\in\mathbb R$ and $\delta>0$. For each sufficiently large $X$ there must be $k-2\le m\le k$ and a real phase $\phi$ such that

$$
\sum_{n=2}^X w_m(n)\frac{1-\cos(\tau\log n-\phi)}2\,(-T(n))
\ \ge\
\sqrt{X^{4+\delta}\sum_{n=2}^X w_m(n)^2}.
\tag{M}
$$

The phase factor lies in $[0,1]$. Replacing the masked discrepancy by $T(n)_-$ and applying Cauchy–Schwarz gives $V(X)\ge X^{4+\delta}$ because the weight norm is positive. This part is drafted in `Moments.lean`. The following derivation of (M) is on paper.

### The discrete transform

Let $\ell(x)=\int_2^x du/\log u$ and $E(x)=\int_2^x(\ell(u)-\pi(u))\,du$ for $x\ge2$. Monotonicity of $1/\log x$ gives $L(m)=\ell(m)+O(1)$. Integrating over unit intervals yields $T(n)=E(n+1)+O(n)$ and $T(n)=E(x)+O(n)$ on $[n,n+1]$.

For $\Re s>1$ set $M(s)=\sum_{n\ge2}T(n)n^{-s-2}$ and $J(s)=s(s+1)M(s)$. The difference between $M(s)$ and $\int_2^\infty E(x)x^{-s-2}\,dx$ extends holomorphically to $\Re s>0$. Indeed each unit interval costs $O_{\mathcal K}(n^{-1-\Re s})$ locally uniformly on a compact set $\mathcal K$, using $E(x)=O(x^2)$ and differentiating the power weight in $x$. Two integrations of the linear kernel then give, up to a holomorphic term on $\Re s>0$,

$$
J'(s)=-\frac{2^{1-s}}{s-1}
-\frac{\zeta'(s)}{\zeta(s)}
-\sum_{p,\ j\ge2}\frac{\log p}{p^{js}}.
$$

In $\Re s>1/2$ the pole at one cancels and the last sum converges normally on compacta. The remaining poles are the nonreal zeros of $\zeta$ there, with residues minus the multiplicities. Only the derivative needs this meromorphic continuation.

### A large coefficient in every block of three

Write $\Theta=\sup_\rho\Re\rho>1/2$ over nontrivial zeros. Choose $t$ so large that

$$
t^2\log\frac{a+3/2}{a-\Theta}>2,
$$

which is possible because the limit is $3/2+\Theta$. The real center $a$ has distance strictly greater than $a-\Theta$ from the zeros in $\Re s>1/2$, by discreteness and absence of real zeros there. Choose $R$ just above $a-\Theta$ and below that distance and $a-1/2$. Choose $0<b<a+3/2$ so that $t^2\log(b/R)>2$.

Shift the center to $s_0=a+i\tau$ near the ordinate of a zero with $a-\Re\rho<R$. A small change of $\tau$ gives a unique closest distinct zero $\rho_*$ at distance $r<R$. Only finitely many zeros compete in a bounded disk and for each pair a tie occurs at most once or never.

Write $C_m(\tau)=[z^m]M(s_0-z)$, so the coefficient is the sum with weights $w_m(n)n^{-i\tau}/m!$. At the real center, integrating the holomorphic derivative on a disk slightly larger than $R$ yields $C_m(0)=O(R^{-m})$. At the shifted center, subtraction of the nearest simple pole of $-J'(s_0-z)$ and Cauchy's estimate give, for some $r_1>r$,

$$
k[z^k]J(s_0-z)=m_{\rho_*}(s_0-\rho_*)^{-k}+O(r_1^{-k}).
$$

The coefficient of $J$ is a fixed linear combination of $C_k(\tau),C_{k-1}(\tau),C_{k-2}(\tau)$. Thus for every large $k$ at least one of these has absolute value $\gg r^{-k}/k$.

### Truncation and normalization

In both the shifted and unshifted coefficients, the tail $n>X$ is $O(X^{-t}u^{-m})$ for any fixed $0<u<a-1-t$. This follows from $|T(n)|\ll n^2$, $1\le(n/X)^t$ and $(\log n)^m/m!\le n^u/u^m$. Take $u$ close enough to $t(t+1)=a-1-t$ that $t^2\log(a/u)<t$, possible since $\log(1+1/t)<1/t$. Both tails are $o(r^{-k}/k)$.

Pick the phase so that the real projection of the truncated shifted coefficient equals its modulus. The left side of (M) divided by $m!$ is half this modulus minus half the truncated real-center coefficient. It is $\gg r^{-k}/k$. Also

$$
\frac{\|w_m\|_2}{m!}\le b^{-m}
  \left(\sum_{n\ge2} n^{-2(a+2-b)}\right)^{1/2}
  \ll b^{-m}.
$$

The normalized moment is thus $\gg (b/r)^k/k$. Since $t^2\log(b/r)>2$, it eventually exceeds $X^{2+\delta/2}$ for some fixed $\delta>0$. This gives (M) at all large cutoffs with the order and phase allowed to vary. No hypothesis on twin gaps is present.

## 5. The remaining analytic inputs on paper

The following arguments explain how the continuous margin and two small-divisor estimates enter the reduction.

* On RH, the integrated explicit formula for $x^2/2-\int_0^x\theta(u)\,du$ has a prime-square coefficient $2/3$ at order $x^{3/2}$. The sum of absolute zero coefficients is at most $2+\gamma-\log(4\pi)<0.047$. Partial summation with the convex kernel $(x-u)/\log u$ gives $E(x)\gg x^{3/2}/\log x$. The $O(n)$ sampling loss preserves a positive margin for $T(n)$.
* The odd Möbius series with coefficients $\mu(d)/\varphi(d)$ factors as $G(s)/\zeta(1+s)$ with $G$ absolutely convergent in a neighborhood of zero. Partial summation with the classical PNT error for the Möbius function gives $\sum \mu(n)/n=0$ and $\sum \mu(n)\log(n)/n=-1$. Convolution gives $M_X\to G(0)=2\prod_{p>2}(1-(p-1)^{-2})>1$. The last strict inequality follows by comparison with the full product over integers $j\ge2$, which equals $1/2$ and includes the extra factor at $j=3$.
* Bombieri–Vinogradov applies to $-2\bmod d$ for odd $d$ through the cube cutoff. The factor $\log(X+2)$ costs one logarithm. Removing prime powers from the progression count costs $O(X^{1/3}\sqrt X\log^3 X)$ after weighting, which is $o(X)$. Omitting the prime 2 also costs $o(X)$.

## 6. Source map and verification boundary

These sources use the existing `attack-on-tpc` package, Lean 4.33.0 and `AttackOnTPC.ArithmeticCore`. The package defaults are unchanged.

| Path under `attack-on-tpc/AttackOnTPC/RHTPC/` | Purpose |
|---|---|
| `main.lean` | Both implications, exact target type via `conditionalClosure_of_bounds` and the existing GP tail equivalence |
| `Spine/Definitions.lean` | Frozen quantities, CX and target |
| `Spine/AnalyticInputs.lean`, `Spine/ExplicitMargin.lean`, `Spine/Moments.lean`, `Spine/MeanError.lean` | Analytic proof parameters and the reductions to the bounds in use |
| `Spine/Forward.lean`, `Spine/Reverse.lean` | Direction-specific arguments and dependencies |
| Other files in `Spine/` | Rank, sampling, finite sieve, Möbius split, divisors, weights and prime powers |

The intended isolated target is `+AttackOnTPC.RHTPC.main:leanArts`. Static review covers the local import graph and checks for proof placeholders. It cannot establish that Lean accepts the terms. Even a successful build of this draft would verify only the implication **from the explicit proof parameters**. The sole-CX theorem requires the four analytic proofs and native verification.
