# A single arithmetic pairing for the Collatz density test

**Research note · 30 December 2026 · Paper deductions with a finite audit · WX02 remains open**

The [Prime Transfer note](Inputs.md) uses two independently selected prime factors in (P37). Here one can instead preassign **one partner to each start** by a binary arithmetic rule. The partner map is its own inverse. The paired starts even have identical low bits. No prime-distribution theorem enters this pairing.

Let $\tau(n)$ be ordinary first hitting time of 1, possibly infinite. Let $\delta_1$ be the natural density of eventual successes, $b=1-\delta_1$, $X=2^m$ and $T=8(m+1)$. Write $d_m(n)=\mathbf1_{\tau(n)>T}$. In the dyadic interval $[X,2X)$ this agrees with the individual deadline in (P9) except possibly at $X$.

**Paper results under the stated inputs.** On the full interval the pairing below uses the finite-clock density from AX1 and the meeting bound AX2. On the thinner sample with $r=\lfloor m^{3/4}\rfloor$ it uses AX1 and (P26). For either sample, if $\pi_m$ denotes the pairing and $n$ is uniform in the sample, then

$$
\Pr[d_m(n)\ne d_m(\pi_m n)]\longrightarrow 2b\delta_1,\qquad
\Pr[d_m(n)=d_m(\pi_m n)=1]\longrightarrow b^2.
\tag{1}
$$

The second limit stays the same if we count **any equality of truncated first-hit times**, with all late starts assigned a single symbol, assuming the central limit statement of AX1. Thus the vanishing of one collision fraction along any unbounded subsequence suffices. Section 4 gives a different test that checks only whether two finite orbit prefixes meet.

## 1. Sampling and the partner map

Take one of the following choices. All limits are as $m\to\infty$.

| Sample | Omitted bits $r$ | Stride $D$ | Meeting input |
| --- | --- | --- | --- |
| Entire interval | $0$ | $1$ | AX2 |
| Polynomial thinning | $\lfloor4\log_2 m\rfloor$ | $2^r-1$ | AX2 |
| Subexponential thinning | $\lfloor m^{3/4}\rfloor$ | $2^r-1$ | (P26) |

Set $t=m-r$, $N=2^t$. Select any $0\le a<D$ and take $n_j=X+a+Dj$ for $0\le j<N$. The last two samples select one fixed position per cell of $D$ consecutive integers in a prefix of length $DN=X-N$. The missing fraction is $2^{-r}$. Taking $a=(-X)\bmod D$ makes every selected start a multiple of $D$. The proof is uniform in the choice of $a$.

For large $t$ define

$$
s=\max\{1,\lfloor(3/2)\log_2 t\rfloor-1\},\quad
q=2^s,\quad L=q^2,\quad d=t-2s,\quad k=\lceil d/s\rceil.
$$

Split the index as $j=Lx+i$, $0\le i<L$, $0\le x<2^d$. Regard the two groups of $s$ low bits of $i$ as $u,v\in\mathbb F_q$, respectively, with $u$ the least significant group. Use a fixed polynomial basis. For reproducibility the [audit program](Prime-transfer-pairing.py) takes the first monic irreducible binary polynomial of degree $s$ in integer bit order.

Form the mask $A_i$ from the first $d$ bits of the concatenation, least significant block first,

$$
(v,uv,u^2v,\ldots,u^{k-1}v).
$$

Define $\pi_m(n_{Lx+i})=n_{L(x\mathbin{\oplus} A_i)+i}$, where $\oplus$ is bitwise exclusive-or. The low bits are unchanged, so applying the rule twice returns the original start. Fixed points are allowed. The two starts agree modulo $L$, hence share their first $2s$ shortcut parity bits. The rule uses no observed clock labels.

## 2. A finite inequality for arbitrary labels

Write $H(n)=n/2$ for even $n$ and $H(n)=(3n+1)/2$ for odd $n$. Let $o_t(n)$ count odd inputs during $t$ shortcuts. Use the state $S(n)=(H^t(n),o_t(n))$. In each block $x$ choose a most frequent state $S_x$. Let $\eta$ be the fraction of indices at which $S(n_{Lx+i})\ne S_x$.

For any label $Y(n)$ determined by $S(n)$, let $p_c$ be the fraction carrying label $c$. The label alphabet may grow with the sample. Then

$$
\left|\Pr[Y(n)=Y(\pi_m n)]-\sum_c p_c^2\right|
\le 4\eta+\frac{k-1}{q}.
\tag{2}
$$

The same bound holds for simultaneous membership of both starts in any one label class compared with $p_c^2$.

### Why the masks mix block indices

On the vector space of $d$ bits consider the averaging operator $Pf(x)=L^{-1}\sum_i f(x\oplus A_i)$. A character is a sign given by a binary linear functional. A nonconstant character on $d$ bits extends to the $k$ field blocks by ignoring excess bits. Its exponent is a sum of linear functionals $\ell_j$ on the respective blocks, at least one of which is nonzero.

Fix a nonzero binary linear functional $\ell$ on the field. Each $\ell_j$ has the form $\ell_j(z)=\ell(c_jz)$ for a unique field element $c_j$. Indeed the map from $c$ to this functional is injective by invertibility of multiplication by a nonzero $c$, and both sets have size $q$. Averaging the character over $v$ gives zero unless $\sum_{j<k} c_j u^j=0$, when it gives one. The polynomial is nonzero, of degree at most $k-1$. Thus every nonconstant eigenvalue of $P$ lies in $[0,(k-1)/q]$.

For the label assigned to $S_x$, let $f_c(x)$ be its class indicators and $\bar p_c$ the class fractions. The collision probability for these block labels is $\sum_c\langle f_c,Pf_c\rangle$ under uniform averaging. Orthogonality of the sign characters bounds its excess over $\sum_c\bar p_c^2$ between zero and

$$
\frac{k-1}{q}\sum_c\|f_c-\bar p_c\|_2^2
=\frac{k-1}{q}\left(1-\sum_c\bar p_c^2\right).
$$

Replacing the labels by the original ones changes a paired comparison on at most $2\eta$ of the sample because the partner map is a permutation. The independent comparison changes by at most another $2\eta$. The identical argument for one indicator gives the joint membership estimate, proving (2).

## 3. Where Collatz dynamics enters

Let $\varepsilon_t(H_0)$ be the largest fraction of residues modulo $2^t$ on which the states of $z$ and $z+h$ differ, over $1\le h\le H_0$. This comparison is periodic. Shifting both starts by $2^t$ preserves their parity words and adds $3^{o_t}$ to each endpoint, with the same increment when the odd counts match.

**From meeting to blocks.** The modal error within a block is at most the probability that two independent uniform entries of the block have different states. Indeed $1-\max p_c\le1-\sum p_c^2$. Count ordered pairs by their positive lane difference $h$ and include the reverse order. For fixed $h$ each possible earlier index is counted at most once. Since $D$ is odd, $n_j$ traverses a complete system modulo $2^t$. Consequently

$$
\eta\le \frac{2}{NL}\sum_{h=1}^{L-1}\#\{0\le j<N:S(n_j)\ne S(n_j+Dh)\}
\le 2\varepsilon_t(DL).
\tag{3}
$$

This also explains why the input only needs to be uniform in a single fixed shift. No bound on a union over all shifts is needed.

For the first two samples $DL\le t^7$ eventually, since $L\le t^3/4$ and $m/t\to1$. AX2 of the source note gives $\varepsilon_t(DL)\le t^{-1/2+o(1)}$. For the last sample (P26) gives $O(\sqrt{(1+\log(2+DL))/t})=O(m^{-1/8})$. Also $(k-1)/q=O(t^{-1/2}/\log t)$. These rates concern the error relative to **the empirical independent comparison**. No rate of convergence to $b$ is being assumed.

**From the progression to the interval.** No start at least $X$ can hit 1 before $t$ shortcuts, since $H^j(n)\ge n/2^j$. The only intermediate ordinary state skipped by an odd shortcut is at least 4. Thus $\tau(n)=t+o_t(n)+\tau(H^t(n))$, including the value infinity. For the cell with left endpoint $X+Dj$, compare position $a$ with any other fixed position $a'$. The earlier positions again traverse a complete residue system. The fraction with different clocks is at most $\varepsilon_t(D)$, using the positive difference when the positions differ. Averaging over $a'$ shows that the empirical clock law on the progression differs in total variation from that on the full interval by at most $\varepsilon_t(D)+2^{-r}$ for the two thinned samples. For $r=0$ the two laws coincide.

By AX1 the late fraction on $[X,2X)$ tends to $b$, since $8/\log 2$ is strictly larger than the central ordinary-time coefficient. The same holds for each sample. Apply (2) to the binary late indicator to get (1).

## 4. Three different tests of the remaining step

### A threshold at the central time

At the ordinary central deadline $T_0=\lfloor c\log X\rfloor$, $c=3/\log(4/3)$, AX1 gives on-time fraction $\delta_1/2$ on the dyadic interval by subtracting the two prefix counts. The centering shift at $2X$ is bounded, so the normalized shift tends to zero. The same holds for the progression by section 3. Let $D_m^0$ be the paired disagreement fraction for the two central on-time indicators. By (2),

$$
D_m^0\ \longrightarrow\
2\frac{\delta_1}{2}\left(1-\frac{\delta_1}{2}\right)
=\frac{1-b^2}{2}.
\tag{4}
$$

Thus $\limsup D_m^0\ge1/2$ is equivalent to density one. At precision $e>0$, a limsup at least $(1-e^2)/2$ gives $b\le e$. A single large finite disagreement fraction has no such implication.

### A clock collision at the longer time

Use $Y(n)=\min(\tau(n),T+1)$, with the same symbol $T+1$ for every late start. By the continuous central limit in AX1, the largest fraction at a single finite clock value on the dyadic interval tends to zero. To see this, restrict the centered, scaled clocks to any fixed compact interval, partition it into bins with arbitrarily small limiting normal mass, and use that the total mass of finite clocks tends to $\delta_1$. Expanding the compact interval bounds the omitted finite tails. The total variation argument gives the same conclusion on the progression. Hence the sum of squares of the masses of all values up to $T$ tends to zero. The remaining atom tends to $b$. It follows that

$$
\Pr[\min(\tau(n),T+1)=\min(\tau(\pi_m n),T+1)]\longrightarrow b^2.
\tag{5}
$$

The collapse of late values into one symbol is essential to this finite test. Equations (1) and (5) involve different collision events.

### A test that never asks whether the common state is 1

Run both ordinary orbits for $T$ steps. Let $U_m$ be the fraction of pairs whose two sets of visited states are disjoint, allowing different times on the two paths. If both succeed by $T$, they intersect. A genuine failure and an eventual success cannot intersect. Equations (2)–(3) also apply to the mathematical indicator of eventual failure, whose sample fraction tends to $b$. Therefore

$$
2b\delta_1\le\liminf_m U_m\le\limsup_m U_m\le1-\delta_1^2.
\tag{6}
$$

Since $\delta_1>0$, $\liminf U_m=0$ is equivalent to $\delta_1=1$. The upper endpoint in (6) also shows that $U_m$ differs from $2b\delta_1$ by at most $b^2+o(1)$ on the upper side. These statements require no classification of additional cycles or infinite orbits.

## 5. What the finite checks show

The [Python audit](Prime-transfer-pairing.py) uses exact integer arithmetic for the map, the mask spectrum and the inequalities. The [full CSV](Prime-transfer-pairing.csv) records the empirical block error and the clock collision fractions. Counts are over oriented starts, including fixed points. In each row the independent comparison is $2p(1-p)$ for the **observed** late fraction $p$. All rows here use $T=8(m+1)$.

| m | Stride | Starts | Late | Both late | Disagreement | Independent |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 1 | 4,096 | 1,542 | 713 | 0.4048 | 0.4695 |
| 14 | 1 | 16,384 | 6,104 | 2,588 | 0.4292 | 0.4675 |
| 16 | 1 | 65,536 | 23,272 | 9,196 | 0.4296 | 0.4580 |
| 16 | 255 | 256 | 88 | 46 | 0.3281 | 0.4512 |
| 18 | 1 | 262,144 | 92,569 | 37,095 | 0.4232 | 0.4569 |
| 18 | 255 | 1,024 | 358 | 160 | 0.3867 | 0.4548 |
| 20 | 1 | 1,048,576 | 353,548 | 137,838 | 0.4114 | 0.4470 |
| 20 | 511 | 2,048 | 765 | 351 | 0.4043 | 0.4680 |
| 21 | 1 | 2,097,152 | 717,970 | 283,856 | 0.4140 | 0.4503 |
| 21 | 511 | 4,096 | 1,465 | 588 | 0.4282 | 0.4595 |
| 22 | 1 | 4,194,304 | 1,409,696 | 547,990 | 0.4109 | 0.4463 |
| 22 | 1023 | 4,096 | 1,384 | 551 | 0.4067 | 0.4474 |

Here are the three tests of section 4. The central deadline is computed by the integer comparison $4^j\le X^3 3^j$. The disjoint fraction uses the actual sets of visited ordinary states through $T$. Pairs known to have reached 1 in both orbits by $T$ are counted as intersecting directly.

| m | Stride | Central deadline | Central disagreement | Truncated collision | Disjoint |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 1 | 86 | 0.4160 | 0.2261 | 0.3667 |
| 14 | 1 | 101 | 0.4498 | 0.2085 | 0.3844 |
| 16 | 1 | 115 | 0.4663 | 0.1716 | 0.3916 |
| 16 | 255 | 115 | 0.3281 | 0.3281 | 0.3125 |
| 18 | 1 | 130 | 0.4636 | 0.1736 | 0.3822 |
| 18 | 255 | 130 | 0.4199 | 0.2383 | 0.3496 |
| 20 | 1 | 144 | 0.4614 | 0.1638 | 0.3723 |
| 20 | 511 | 144 | 0.4287 | 0.2549 | 0.3662 |
| 21 | 1 | 151 | 0.4602 | 0.1680 | 0.3788 |
| 21 | 511 | 151 | 0.4448 | 0.1890 | 0.3857 |
| 22 | 1 | 159 | 0.4606 | 0.1635 | 0.3721 |
| 22 | 1023 | 159 | 0.4556 | 0.1826 | 0.3594 |

The finite run found a first hit for every start below $2^{23}$. At $m=22$ on the full sample, 1,409,696 starts still missed the deadline. The modal state error there was about 0.926, making the error bound in (2) numerically uninformative. The calculation checks implementation and finite identities. It supplies no estimate of the limiting deficit.

The asymptotic statements use the [Prime Transfer inputs](Inputs.md), especially AX1, AX2 and (P26). The [checked Lean endpoint](https://github.com/randogelist/attack-on-stokes/blob/ed5f21430c220039643252769339823130f8853b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/main.lean#L68-L73) supplies positivity. No new Lean certification is claimed. Proving the required limit in any one of the tests remains open.

[Critical moment refinement](Prime-transfer-moment.md) · [Previous arithmetic note](Prime-transfer-arithmetic.md) · [Density and first arrival](history/Delta-one-assembly.md)
