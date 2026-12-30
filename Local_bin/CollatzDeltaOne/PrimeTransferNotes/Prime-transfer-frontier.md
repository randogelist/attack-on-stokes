# The Collatz frontier constant in the pairing tests

**30 December 2026 · Natural density of reaching 1 · Exact constants and paper deductions**

Let $\delta_1$ be the natural density of positive starts whose ordinary Collatz orbit reaches 1. Put $b=1-\delta_1$. The quantity to insert for $d'_0$ in (P37) of [Prime Transfer](Inputs.md) is the explicit lower bound $a$ below. We keep $\delta_1$ itself variable.

* The prime test at precision $e_j=(4.45\cdot 10^{-15})^{j+1}$ now reads $\liminf J_m\le a e_j$. It implies $b\le e_j$ under the prime transfer hypothesis.
* Under the clock and meeting estimates, the ordinary pairing gives a second way to recover the density. Twice the central disagreement minus half the late disagreement tends to $\delta_1$.
* Under either pairing's assumptions, a failure at or below $N$ would force limiting disagreement of at least $2g_N(1-g_N)$. Section 4 gives an explicit bound for the multiples of five. Section 5 strengthens the density and failure constants on paper.

## 1. Which constant enters the tests

**Lean inputs.** [PrimeTransfer.frontier](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean#L258-L278) now uses [Center.bound](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Center.lean#L16-L24). The central density build verified [TowardOne.central_density](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/main.lean#L670-L680). The updated PrimeTransfer build completed successfully with 8,841 build jobs. The log lists only propext, Classical.choice and Quot.sound for frontier, one_root, Center.density, Center.decimal, Component.explicit_gap and the four Precision results. Both builds use the same successful-start count and the same cutoff.

| Source | Cutoff $d$ | Rank $R=50d$ | Decimal exponent |
| --- | ---: | ---: | ---: |
| [Previous Front.bound](https://github.com/randogelist/attack-on-stokes/blob/0b55a273fd7e7c6eea8860a07fb1e5df5039119a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Front.lean#L17-L36) | $\approx3.69213\cdot10^{122}$ | $\approx1.84607\cdot10^{124}$ | 124 |
| [Current Center.bound](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Center.lean#L39-L57) | $2^{336}$ | $\approx6.99920\cdot10^{102}$ | **103** |
| Section 5, paper proof | $3\cdot2^{332}$ | $\approx1.31235\cdot10^{102}$ | **102** |

**Recalibration.** Sections 1–4 use the second row, $d=2^{336}$. The first row is the previously checked frontier. The [arithmetic check](Prime-transfer-frontier.py) retains both exact cutoffs. The improved third row changes the counting argument and requires the separate proof in section 5.

Use natural logarithms and $\mu=\tfrac12\log(4/3)$. Expanding [floorAt](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Close.lean) gives

$$
T=100\cdot2^{336},\qquad R=50\cdot2^{336},\qquad
P=2\cdot3^{R-1},\qquad \boxed{a=\frac1{16\mu\,2^P}}.
\tag{1}
$$

The depth $T$ in the proof is separate from the deadlines for individual trajectories. Central.density and Central.decimal give

$$
a\le\delta_1\le 1,\qquad \boxed{\delta_1>10^{-10^{10^{103}}}}.
\tag{2}
$$

The exact floor $a$ is stronger than the decimal display. Thus $0\le b\le1-a$. Both $b=0$ and positive $b$ are still possible from this inequality alone.

### Transferring the failure bound

A positive nonterminating $n\le N$ forces $b\ge g_N$ with

$$
C=32\cdot5^{2\cdot3^R}=32\cdot5^{3P},\qquad g_N=\frac{1}{CN}\quad(N\ge1).
\tag{3}
$$

The [checked explicit_gap](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Component/OrdinaryGap.lean#L63-L67) uses the second row directly. The central estimate changes the histogram power from 8 to 6, so the cost test uses a **fourth power** in place of the previous sixth power. For

$$
A_c=\frac{16+108\cdot11^8\,2^{1546}}{2^{322}},\qquad
B=\frac{2^6\,6!}{(99/100)(1/100)^6},\qquad
W_c=(3^{40}+1)\,50\cdot101^3(A_c+B),
$$

[Central.histogram and fourth_budget](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Central.lean#L105-L157) and [Rate.linear_rate_from](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Rate.lean#L42-L54) with parameter 3 supply a one-step loss of at most $K/(t+1)^2$ for all $t\ge T$, where $K=W_c/d^3$. In particular $K/T=W_c/(100d^4)\approx0.109081241<1/4$. The input to [reserve_of_rate](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Component/LayerBank.lean#L149-L164) is satisfied. Apply [Component.deficit](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Component/OrdinaryGap.lean#L41-L60) to obtain $1\le Cn(1-\delta_1)$. Since $1/8\le\mu\le1/6$, we have $0<g_N<a<1/2$.

The [precision theorems](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Precision.lean#L13-L123) use Center.bound. The quantitative test on multiples of five and the smaller analytic cutoff in sections 4–5 are paper deductions. The prime estimates still require populated lists and transfer. Reconstruction still requires the two ordinary-clock limits.

## 2. What the two clocks measure

Use the [previous deterministic pairing](Prime-transfer-pairing.md) in $[2^m,2^{m+1})$. Let $D_m$ be the disagreement fraction for missing the ordinary deadline $8(m+1)$, $D_m^0$ the disagreement at the central deadline $\lfloor 3m\log 2/\log(4/3)\rfloor$, $Q_m$ the fraction with both members late and $U_m$ the fraction of disjoint orbit prefixes through the longer deadline.

This section uses AX1 for the ordinary clock and AX2 for the full sample, with (P26) in place of AX2 for the subexponentially thinned sample. The central claim uses the central limit part of AX1. Under those hypotheses the [pairing calculation](Prime-transfer-pairing.md#4-three-different-tests-of-the-remaining-step) yields the following limits.

| Quantity | Limit | Range from the frontier |
| --- | --- | --- |
| Late disagreement | $D=2b\delta_1$ | $2ab\le D\le 1/2$ |
| Central disagreement | $D^0=(1-b^2)/2$ | $a-a^2/2\le D^0\le 1/2$ |
| Both late | $Q=b^2$ | $0\le Q\le (1-a)^2$ |
| Truncated clock collision | $b^2$ | $0\le b^2\le(1-a)^2$ |
| Disjoint prefixes | Limit unnecessary | $2ab\le D\le\liminf U_m\le\limsup U_m\le1-a^2$ |

Eliminating $b^2$ gives the reconstruction formula

$$
\boxed{\delta_1=2D^0-\frac{D}{2}},\qquad b=\frac D2+Q.
\tag{4}
$$

The second identity has an exact finite counterpart. Each pairing is a permutation, so the two orientations of a late versus on-time pair have equal count. Thus $D_m/2+Q_m$ is exactly the observed late fraction. The two deadlines in the first identity need both limit laws.

For **prime pairs**, $u_q$ is the fraction of small-list primes $p$ for which $pq$ misses its individual deadline. Put $J_m=\mathbb E_q[u_q(1-u_q)]$. Under the [populated lists and transfer estimate](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Pairs.lean) of (P35), $J_m\to J=b\delta_1$ and the prime disagreement tends to $2J$. The ordinary and prime limits coincide when their respective hypotheses both hold. Neither hypothesis follows from the numerical value of $a$.

## 3. Precision and failure cutoffs

For either late disagreement limit $D$ just described, the [P37 precision test](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Precision.lean#L21-L52) becomes

$$
b\le\frac{D}{2a}=8\mu\,2^P D,\qquad
J\le \frac{e_j}{16\mu\,2^P}\ \Longrightarrow\ b\le e_j.
\tag{5}
$$

For the specific sequence $e_j$, the condition $e_j<a$ first holds at the integer

$$
j_*=\left\lfloor\frac{P\log 2+\log(16\mu)}{\log(1/(4.45\cdot10^{-15}))}\right\rfloor.
$$

This follows by taking logarithms in $e_j<a$ and using the exponent $j+1$. There is a sharper test that avoids dividing by $a$. The two roots of $2b(1-b)=\varepsilon$ are symmetric around $1/2$. When $\varepsilon<2a(1-a)$ the larger root exceeds $1-a$ and is excluded. Thus

$$
D\le\varepsilon<2a(1-a)
\quad\Longrightarrow\quad
b\le\frac{1-\sqrt{1-2\varepsilon}}2
=\frac{\varepsilon}{1+\sqrt{1-2\varepsilon}}.
\tag{6}
$$

Strictness at the branch threshold matters because $b=1-a$ gives equality there. For $0<e<a$, the simple condition $J\le e(1-e)$ suffices for $b\le e$. For $e\ge a$, $J<a(1-a)$ suffices. For the ordinary pairing, $\liminf U_m$ can replace the upper bound on $D$ in (6).

### What one counterexample would force

Suppose some $1\le n\le N$ fails. Then both $b$ and $\delta_1$ are at least $g_N$. Multiplying these two lower bounds directly loses the constraint that the two quantities sum to 1. Instead use

$$
D-2g_N(1-g_N)=2(b-g_N)(\delta_1-g_N)\ge0.
\tag{7}
$$

This sharpens the lower bound $2ag_N$ in [pair_gap](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean#L186-L200). Equality in (7) is possible at $b=g_N$ using the interval constraints alone. Each row gives a separate sufficient test for termination of every positive start through $N$ under that row's analytic inputs.

| Observable | Necessary if a failure exists through $N$ | Sufficient for all starts through $N$ |
| --- | --- | --- |
| Late disagreement | $D\ge2g_N(1-g_N)$ | $D<2g_N(1-g_N)$ |
| Prime half-disagreement | $J\ge g_N(1-g_N)$ | $J<g_N(1-g_N)$ |
| Central disagreement | $D^0\le(1-g_N^2)/2$ | $D^0>(1-g_N^2)/2$ |
| Both late or truncated collision | $Q\ge g_N^2$ | $Q<g_N^2$ |
| Disjoint prefixes | $\liminf U_m\ge 2g_N(1-g_N)$ | $\liminf U_m<2g_N(1-g_N)$ |

These are inequalities about limits. A proof for an unbounded sequence of $N$ would cover every positive start. One finite observation, however favorable, has no such force.

### An explicit choice of B-Tier precision

For $N\ge1$ set

$$
j_N=\left\lceil\frac{7P+5+\lceil\log_2 N\rceil}{47}\right\rceil-1.
$$

This integer suffices without evaluating a tower of real powers. Indeed $4.45\cdot10^{-15}<2^{-47}$ and $5^{3P}=125^P<2^{7P}$, so

$$
e_{j_N}<2^{-7P-5-\lceil\log_2 N\rceil}\le \frac{1}{32N\,2^{7P}}<g_N<a.
$$

Under the prime transfer hypotheses, it therefore suffices to prove $\liminf J_m\le e_{j_N}(1-e_{j_N})$ to exclude every failure through $N$. The branch test gives $b\le e_{j_N}<g_N$, contradicting (3) if any such failure exists. This choice is sufficient and need not be minimal. The required upper bound on the limit still has to be proved.

### The other B-Tier tests

Under the [moment hypotheses](Prime-transfer-moment.md) and the subcritical bound of the [arithmetic note](Prime-transfer-arithmetic.md#3-the-critical-moment-of-the-indexed-euler-product), the critical exponent is $r_*=1/b$ for $b>0$, with $r_*=\infty$ when $b=0$. Hence $r_*\ge1/(1-a)$. In particular the moment at order $1+a$ is finite since $(1+a)b\le1-a^2<1$. A failure through $N$ would imply $r_*\le CN$. With divergence at equality, finiteness at order $CN$ would exclude such a failure.

For the normalized three-factor count $A_m$ of the [same sieve sample](Prime-transfer-arithmetic.md#1-the-same-three-factor-sample), retain the inputs of that derivation. Then $\limsup A_m\le4.015625(1-a)$. A failure through $N$ would imply $\liminf A_m\ge 2\log(17/8)g_N$. Under (P35) and (P38), the [semiprime shell difference](Prime-transfer-arithmetic.md#4-what-would-actually-imply-density-one) $B_m-J_m$ tends to $b^2$ and has the same cutoff as $Q$.

## 4. A quantitative test on the multiples of five

**Paper deduction from the frontier constants.** This section uses natural density, (1) and (3). It needs no clock distribution, adjacent meeting estimate or prime transfer.

Take $H(n)=n/2$ for even $n$ and $H(n)=(3n+1)/2$ for odd $n$. On the first $X$ positive multiples of five, let $A_5(X,L)$ count **ordered pairs** whose shortcut trails from times 0 through $L$ are disjoint. The finite predicate in [Progressions.pairCheck](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Progressions/Agreement.lean#L93-L100) is $k\le X$ and $kA_5(X,L)<X^2$. The [one_root theorem](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean#L219-L229) specializes the test to 5. The checked [Progressions.density_iff_pairs](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Progressions/Agreement.lean#L127-L138) applies at $m=b_{\rm AP}=5$ directly. Successful checks at unbounded $k$ suffice because the same data pass at every smaller positive precision.

Put $\lambda=135/8192$. If any $1\le n\le N$ fails, the following obstruction holds uniformly over the time budget.

$$
\boxed{\liminf_{X\to\infty}\ \inf_{L\ge0}\frac{A_5(X,L)}{X^2}
\ \ge\ 2\lambda g_N(1-\lambda g_N).}
\tag{8}
$$

Thus a strict upper bound below the right side rules out failure through $N$. The infimum permits a different time budget at each sample size. It does not impose any computable rate of convergence.

### A counting proof

Let $S$ be either the set of starts reaching 1 or its complement in the positive integers. Write $s$ for its density. Membership is unchanged by $H$ and by doubling. Consequently the odd members up to $x$ number $sx/2+o(x)$, by subtracting the count of evens. Define $A(n)=4n+1$ on odd $n$. Since $H(A(n))=4H(n)$, this also preserves membership. Among the odd members discard those congruent to 5 modulo 8, exactly the image under $A$ of the odd members. The remaining set has counting function $3sx/8+o(x)$.

Map each remaining odd $n$ injectively to a positive multiple $y$ of 5 belonging to the same set $S$. For $n\bmod 5=0,1,3$ use respectively $4n$, $4A(n)$ and $4(3n+1)$. For residues 2 and 4 use the table below. A row $(j,e_1,\ldots,e_q)$ means to start at $A^j(n)$, apply $B_{e_1},\ldots,B_{e_q}$ in order, and multiply the final result by $2^{2-q}$, where

$$
B_e(v)=\frac{2^e v-1}{3}.
$$

Every listed branch has a positive odd integer output and $H^e(B_e(v))=v$. Both integrality and divisibility by 5 follow by substitution modulo 45, since no more than two divisions by 3 occur.

| $n\bmod 45$ | $(j,e_1,\ldots,e_q)$ | $n\bmod 45$ | $(j,e_1,\ldots,e_q)$ |
| --- | --- | --- | --- |
| 2, 17, 32 | $(0,3)$ | 4, 19, 34 | $(0,2)$ |
| 7 | $(1,1,2)$ | 9 | $(1,2,2)$ |
| 12, 27, 42 | $(1,2)$ | 14 | $(2,2)$ |
| 22 | $(0,6,2)$ | 24 | $(2,1,2)$ |
| 29 | $(0,1,2)$ | 37 | $(0,2,2)$ |
| 39 | $(1,6,2)$ | 44 | $(0,5,2)$ |

To recover $n$, if $v_2(y)\ge3$ then $y=4(3n+1)$. Otherwise remove all powers of 2 and apply $v\mapsto(3v+1)/2^{v_2(3v+1)}$ exactly $2-v_2(y)$ times. This recovers $A^j(n)$, including the two direct cases with $v_2(y)=2$. Undo $A$ while the value is 5 modulo 8. The original $n$ was chosen outside that class, which proves uniqueness.

The affine formulas all satisfy $9y\le1024n+249$. For example, residue 39 gives $9y=1024n+249$. The [exact check](Prime-transfer-frontier.py) verifies the inequality and divisibility on all 135 allowed classes modulo 360 using the constant term and slope on each class. Taking $x=\lfloor(45X-249)/1024\rfloor$ ensures $y\le5X$. It follows that

$$
\liminf_{X\to\infty}\frac{\#\{1\le i\le X:5i\in S\}}{X}
\ \ge\ \frac38\frac{45}{1024}s=\lambda s.
$$

In particular the lower natural density of successes **relative to the multiples of five** is at least

$$
\lambda\delta_1\ge\lambda a=\frac{135}{131072\,\mu\,2^P}.
$$

Under the failure premise both densities are at least $g_N$. If $u_X$ is the fraction of failures among the multiples, then $\liminf u_X\ge\lambda g_N$ and $\liminf(1-u_X)\ge\lambda g_N$. Opposite outcomes force disjoint trails for every $L$. Hence $A_5(X,L)/X^2\ge 2u_X(1-u_X)$, proving (8) by the same factorization as (7).

For a concrete precision choose $k_N=\lceil 1/(\lambda g_N)\rceil=\lceil8192CN/135\rceil$. Since $\lambda g_N<1/2$, we have $1/k_N\le\lambda g_N<2\lambda g_N(1-\lambda g_N)$. If checks at this fixed $k_N$ pass for arbitrarily large $X$, with any choice of $L$, then every start through $N$ terminates. A single passing $X$ is insufficient.

**Two useful comparisons.** On the full interval $1,\ldots,X$ the same argument gives the stronger constant $2g_N(1-g_N)$ directly from natural density. On multiples of five, that stronger constant also follows if one adds the paper meeting estimate AX2. For each fixed $h=1,\ldots,4$, compare $5i$ with $5i-h$. With $t=\lfloor(\log_2 X)/2\rfloor$, the latter starts traverse full residue systems modulo $2^t$ and one remainder of size $O(2^t)$. AX2 bounds the disagreeing fraction by $o(1)$. Averaging over $h=0,\ldots,4$ recovers the full interval $1,\ldots,5X$.

**Finite check.** For $X=k=8$, the first eight positive multiples of 5 give 64 ordered pairs. At $L=9$ the disjoint count is 14 and the check fails. At $L=10$ it is 4 and the check passes. This tests one precision. The asymptotic criterion still needs arbitrarily large ones.

## 5. Separate window widths for the two groups of bits

**Paper proof.** The bound $d=2^{336}$ is a hypothesis of Central.histogram. Reducing the cutoff requires a new histogram estimate. The following derivation uses [Staged.stage8](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Staged.lean#L327-L335) and [Central.center](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/CentralEnergy.lean#L142-L165) directly. It requires no clock, prime or pairing estimate.

Set

$$
d'=3\cdot2^{332}=\frac3{16}d,\qquad T'=100d',\qquad R'=50d',\qquad p=2\cdot3^{R'-1}.
$$

With this smaller rank the calibrated constants become

$$
\boxed{a_+=\frac{p}{16\mu(2^p-1)}\le\delta_1},\qquad
\boxed{h_N=\frac{p}{20N\log 2\,(2^p-1)}\le b\quad\text{if a start through }N\text{ fails}.}
\tag{9}
$$

The rank falls by $81.25\%$ and the ratio of the periods is $P/p=3^{R-R'}$. Hence $a_+>a$ and $h_N>g_N$. Since $h_N/a_+=4\mu/(5N\log 2)<1$, the cutoff table, the obstruction on multiples of five and the moment test all allow $g_N$ to be replaced by $h_N$. The new moment cutoff is $1/h_N$.

### Step 1. Count the central pairs and sum the tail

For $n\ge d'$ split the bits into lengths $m=\lfloor n/5\rfloor$ and $\ell=n-m$. Write $i,j$ for the two weights and $h=i+j$. In the notation of [Central.layers](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Central.lean#L92-L103), the histogram error is bounded by the sum of the layer defects. Write $F_{ij}$ for the defect of layer $(h,i)$. The central rectangle is

$$
|i-m/2|\le un,\quad |j-\ell/2|\le vn,\qquad
u=\frac{3}{10\cdot2^{161}},\quad v=\frac{6}{10\cdot2^{161}}.
$$

**Outside the rectangle.** For a fair weight $Z$ of length $s$, either one-sided tail at distance $w$ has probability at most $\exp(-2w^2/s)$. Indeed the exponential moment of $Z-s/2$ is $\cosh(t/2)^s\le\exp(st^2/8)$, by the power series. Markov's inequality at $t=4w/s$ gives the bound, using symmetry for the lower tail. A single weight on that side obeys the same estimate.

Since $m\le n/5$ and $\ell\le0.801n$, the two exponents are at least $2u^2 n/(1/5)$ and $2v^2n/0.801$. At $n=d'$ both exceed 2761, whereas $11\log d'<11\cdot334\cdot0.7<2572$. The ratio $(\log n)/n$ decreases in this range. Thus each outer pair has at least one slice with at most $2^s/n^{11}$ words. Impossible weights have zero count. The [basic layer estimate](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Central.lean#L66-L91) gives $F_{ij}\le4\cdot2^n/n^{11}$. Multiplying by $n^8$ gives at most $4\cdot2^n/2^{322}$ because $n^3\ge2^{322}$.

**Inside the rectangle.** We have $h+1\le0.503n$ and $i+1\ge n/10-un\ge n/10.1$. As $3^{503}<2^{800}$ and $\ell\ge4n/5$, the required condition $3^{h+1}\le2^\ell$ holds. The checked eighth coefficient moment and Central.center give $n^8 F_{ij}\le6(10.1)^8 2^{1546}2^n$. The pair $(i,j)$ determines $(h,i)$ uniquely. Count directly in the two coordinates. There are at most $(2un+1)(2vn+1)\le4.1uvn^2$ central pairs. The last inequality follows by dividing by $uvn^2$ and checking the smallest $n=d'$.

**Combined cost.** There are at most $(n+1)^2\le4n^2$ outer pairs. Summing and dividing by $n^2$ gives $n^6\operatorname{err}(n)\le A'2^n$, where

$$
A'=\frac{16}{2^{322}}+4.1uv\cdot6(10.1)^8\,2^{1546},\qquad
W'=(3^{40}+1)\,50\cdot101^3(A'+B).
$$

For each $t\ge T'$, choose $D=\lfloor t/100\rfloor$ in Rate.linear_rate_from with parameter 3. The new estimate holds for every $n\ge D$, since $D\ge d'$. Thus the source's value $V_t(y)$ obeys $V_t(y)\le V_{t+1}(y)+W'/(D^3(t+1)^2)$. Each block of 100 depths costs at most $W'/(100D^5)$. Summing the first term and bounding the rest by an integral gives

$$
\frac{W'}{100}\sum_{D\ge d'}D^{-5}
\le\frac{W'}{100(d')^4}\left(\frac14+\frac1{d'}\right)
<0.46.
\tag{10}
$$

It follows that $V_t(y)\ge V_{T'}(y)-0.46$ for all $t\ge T'$. This estimate is too large for the direct quarter-loss criterion. We compensate by averaging the available mass over all units.

### Step 2. Average the surviving words over units

For a uniform binary word of length $T'$, expose bits from the end. Write $w_v$ for the number of ones in the last $v$ bits. Keep words satisfying $w_{T'}\le R'$ and $5w_v\le 3v+200$ for every suffix. This is the [median construction](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/Median.lean#L20-L45). The process

$$
L_v=\frac{(3/2)^{w_v}}{(5/4)^v}
$$

has conditional mean $L_{v-1}$ at each step. At a first suffix failure it exceeds $(3/2)^{40}$ since $(3/2)^3>(5/4)^5$. Stop at this failure or at $T'$. The stopped mean is 1 by the finite one-step expectation identity, so the failure probability is at most $(2/3)^{40}<1/1000$. Complementation gives probability at least $1/2$ of weight at most $R'$. Hence more than $0.499$ of all words survive.

Let $M(y)$ be their mass, with a legal weight-$w$ word contributing $3^w/2^{T'}$. Legality fixes a single residue of $y$ modulo $3^w$. Thus $M$ is periodic modulo $3^{R'}$ and its mean over all residues is the surviving fraction. On multiples of 3 the mass is at most $2^{-T'}$ since only the all-even word is possible. The mean over units is therefore greater than $(3/2)(0.499)-2^{-T'-1}$.

For any $z$ coprime to 3, the numbers $2^jz$ with $0\le j<p$ traverse all units modulo $3^{R'}$. Indeed, 2 has order 2 modulo 3 and $v_3(4^{3^i}-1)=i+1$ by induction using cubing. From $M(y)\le V_{T'}(y)$ and (10),

$$
V_t(y)\ge M(y)-0.46,\qquad
\frac1p\sum_{j=0}^{p-1}\bigl(M(2^jz)-0.46\bigr)
>\frac32(0.499)-2^{-11}-0.46>\frac14.
\tag{11}
$$

### Step 3. Transfer the average to the success density

Use the argument of [Median.test and close_at_rank](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/Median.lean#L292-L332), replacing its fixed tail estimate by (11). For each fixed $j$, the inverse weight at depth $t+j$ dominates $V_t(4\cdot2^j)/2^j$. The inverse mass tends to $\mu\delta_1$, and the source's lower-of-frequent estimate turns an eventual lower bound on those weights into a lower bound on $4\mu\delta_1$. Thus

$$
4\mu\delta_1\,2^j\ge M(4\cdot2^j)-0.46.
$$

Sum over $0\le j<p$ and use (11) with $z=4$. The geometric sum on the left is $4\mu\delta_1(2^p-1)$. This proves the first inequality in (9).

### Step 4. Transfer the average to a possible failure

Write $H(x)=x/2$ for even $x$ and $H(x)=(3x+1)/2$ for odd $x$. Suppose $x$ is the least failing positive start and $x\le N$. An even start decreases, as does a start congruent to 1 modulo 4 after two shortcuts if it exceeds 1. Hence $x\equiv3\bmod4$, and $x\ge7$ since 3 reaches 1. The value $u=H(x)$ is odd, fails and is a unit modulo 3.

If $u$ is nonperiodic take $z=u$. Otherwise take $z=2H(u)=3u+1=(9x+5)/2\le5x$. This is a different predecessor of $H(u)$ from $u$. Since a cycle point has only one periodic predecessor, $z$ is nonperiodic. In both cases $z$ is a failing unit and $z\le5N$. Every $y=2^jz$ is also nonperiodic and fails.

For fixed $y$ set $B_t(y)=\{m:1\le m\le2^ty,\ H^t(m)=y\}$. By the source's value upper bound and [bank_bound](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Component/LayerBank.lean),

$$
M(y)-0.46\le V_t(y)\le\sum_{m\in B_t(y)}\frac ym\qquad(t\ge T').
$$

All these predecessors fail. For this fixed $y$ the sets at different depths are disjoint, since membership at two depths would imply $H^k(y)=y$ for a positive $k$. The failure set $F$ has natural density $b$. Partial summation of its counting function $bX+o(X)$ gives $\sum_{m\in F,\,m\le X}1/m=b\log X+o(\log X)$. Sum the previous display from $T'$ to $L$, divide by $L$ and take $L\to\infty$ with $X=2^Ly$. It follows that

$$
b\,y\log 2\ge M(y)-0.46.
$$

Now sum these scalar inequalities over $y=2^jz$, $0\le j<p$. No disjointness between different choices of $j$ is required. Equation (11) gives $b\,z\log 2\,(2^p-1)\ge p/4$. Using $z\le5N$ proves the second inequality in (9).

### Recalibrated B-Tier precision

For $N\ge1$ put

$$
j_N^+=\left\lceil\frac{p+4+\lceil\log_2N\rceil}{47}\right\rceil-1.
$$

Since $20\log2<16$, we have $e_{j_N^+}<1/(16N\,2^p)<h_N<a_+$. Under the transfer hypotheses, $\liminf J_m\le e_{j_N^+}(1-e_{j_N^+})$ excludes failure through $N$. This replaces the term $7P+5$ in section 3 by $p+4$ using (9). The proof of the required liminf estimate is still open.

### Decimal comparison

Since $3^{25}<10^{12}$, we have $P<10^{12R/25}$ and $p<10^{12R'/25}$. Equations (1) and (9) give $a>10^{-P}$ and $a_+>10^{-p}$. Applying $12R<25\cdot336\cdot10^{100}$ and $12R'<25\cdot63\cdot10^{100}$ gives the following more precise displays.

| Basis | Decimal consequence derived here |
| --- | --- |
| Exact Lean floor (1) | $\delta_1>10^{-10^{3.36\cdot10^{102}}}$ |
| Paper refinement (9) | $\delta_1>10^{-10^{6.30\cdot10^{101}}}>10^{-10^{10^{102}}}$ |

Both are still extremely small lower bounds. Neither gives a positive lower bound on the deficit without the additional premise of a failure.

## 6. Arithmetic and finite checks

The [reproducible check](Prime-transfer-frontier.py) verifies the two Lean budgets, the rank comparisons, the window widths, and the tilt and tail inequalities with rational arithmetic. The bound in (10) is approximately $0.456981225$. The conservative rational lower bound on the average in (11) is $73731/256000>1/4$. The script leaves the towers symbolic.

The [12-row calculation](Prime-transfer-frontier.csv) uses the [prior pairing data](Prime-transfer-pairing.csv). Each reported fraction rounded to eight decimal places determines its numerator uniquely, since the largest denominator is $2^{22}$. The finite counterpart of the first formula in (4) gives the following values.

| $m$ | Stride | Starts | Central disagreements | Late disagreements | $2D_m^0-D_m/2$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 1 | 1,048,576 | 483,810 | 431,420 | 0.717077 |
| 21 | 1 | 2,097,152 | 965,024 | 868,228 | 0.713317 |
| 22 | 1 | 4,194,304 | 1,931,902 | 1,723,412 | 0.715756 |
| 22 | 1,023 | 4,096 | 1,866 | 1,666 | 0.707764 |

The earlier audit found a hit for **every** start below $2^{23}$. On the full $m=22$ interval, 1,409,696 starts still missed the late deadline. This shows why $0.715756$ cannot be read as a certified estimate of $\delta_1$. The computations provide no rate for the convergence in (4).

**Open step.** A proof of vanishing limiting disagreement under the transfer assumptions would give $\delta_1=1$. The bounds above quantify how a failure would appear in those limits. They leave the vanishing question open.

[Pairing construction](Prime-transfer-pairing.md) · [Critical moment](Prime-transfer-moment.md) · [Sieve and prime tests](Prime-transfer-arithmetic.md) · [Density and first arrival](history/Delta-one-assembly.md)
