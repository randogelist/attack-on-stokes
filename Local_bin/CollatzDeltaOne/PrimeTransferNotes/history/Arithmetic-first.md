# Two arithmetic reductions for Collatz

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · Research note · Finite computations and a proposed proof**

I would start by sieving possible **least counterexamples**. The first calculation below excludes 99.671829% of the residue classes for a minimum. The second calculation concerns the explicit positive density bound. It replaces a large count of carry histories with an average over four equally spaced phases. The resulting candidate cutoff for the inverse-mass argument is $T=2^{528}$. The density floor remains extremely small.

Neither calculation establishes density one. I use $H(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. The density $\delta$ is the limiting fraction of all positive starts that reach 1, which is the same for the ordinary and shortcut maps. See the [earlier synthesis](Delta-one-assembly.md) for the argument that one counterexample would imply $\delta<1$.

## 1. A finite sieve for the least bad start

If a least positive counterexample $m$ exists, no smaller positive $n$ can have $H^\ell(n)=H^k(m)$ for any $\ell,k$. The reason is that $H^k(m)$ is bad and so is every start which reaches it. This condition excludes classes even when the forward path of $m$ does not descend below $m$ during the test.

**Small example.** If $m=64q+15$, then $H^6(m)=81q+20=H(54q+13)$ with $54q+13<m$. Hence the entire class is excluded. On the ternary side, $m=9q+4$ is excluded by $H^3(8q+3)=9q+4$. Both tests work by merging paths.

**Binary test.** Direct iteration settles starts below 25. For each binary prefix of length $k$, use its smallest representative $m\ge25$. Write $y=H^k(m)$ and let $r$ be the number of odd departures. Every lift $m'=m+2^k t$ with $t\ge0$ reaches $y'=y+3^r t$ in $k$ steps with the same parities. Search backward from $y$ with the two possible moves $z\mapsto2z$ and, for $z\equiv2\bmod3$, $z\mapsto(2z-1)/3$.

If a path of length $\ell$ with $w\le r$ odd inverse steps gives $n<m$ and $2^\ell3^{r-w}\le2^k$, discard the entire class. The same inverse path remains legal and gives $n'=n+2^\ell3^{r-w}t<m'$. At each odd inverse the remaining power of 3 ensures integrality. The computation extends only surviving prefixes to depth 31, allowing up to 16 inverse steps at each node, including zero.

**Ternary test.** For $1\le m\le3^{13}$, start the reverse search directly at $m$. If $w\le13$, $n<m$ and $2^\ell\le3^w$, then lifting $m$ by $3^{13}t$ lifts $n$ by $2^\ell3^{13-w}t$, so the entire ternary class is excluded. The slope test forces $\ell\le20$. This search includes all paths within these budgets.

**Safe pruning.** After at most $h$ further odd inverses, every descendant of $y$ is at least $(y+1)(2/3)^h-1$. Doubling only raises this lower bound. If even using the remaining odd budget immediately cannot satisfy the slope inequality, the branch can also be dropped. The checker uses a conservative one-unit margin in the size comparison.

| Necessary test | Classes retained | Classes tested or covered |
|---|---:|---:|
| Binary through 20 steps | 15,873 | 1,048,576 |
| Binary through 31 steps | 13,208,452 | 2,147,483,648 |
| Ternary with at most 13 odd inverses | 850,656 | 1,594,323 |
| Combined by the Chinese remainder theorem | 11,235,848,944,512 | 3,423,782,572,130,304 |

Thus at most **0.32817064%** of classes can contain the least counterexample. This is roughly a 305-fold reduction in the number of candidates over a full period. It says nothing directly about the percentage of all starts which fail. A single surviving minimum can have many predecessors.

The [standalone Node.js sieve](Minima-sieve.cjs) computes both factors without allocating the combined period. It also checks the smaller counts for 20 binary steps and 9 ternary odd inverses.

## 2. A sharper asymptotic count of minima

Let $\mathcal M$ be the minima of the components under the equivalence relation of having forward paths that meet. Put $a=\log 2/\log3$ and $\beta=-a\log_2 a-(1-a)\log_2(1-a)=0.949955527\ldots$. The following proposed bound improves the $0.94999$ exponent from the earlier combination and gives summability at the endpoint.

$$
\#(\mathcal M\cap(X,2X])\ll \frac{X^\beta}{(\log X)^{3/2}},
\qquad \sum_{m\in\mathcal M}m^{-\beta}<\infty .
\tag{1}
$$

For $k=\lfloor\log_2 X\rfloor$, every length-$k$ parity word describes one class modulo $2^k$. This follows by induction since adding $2^k$ leaves the earlier parities unchanged and flips the next one. Each word therefore represents at most two integers in $(X,2X]$. For a minimum $m$, every iterate stays above or at $m$. If $r_j$ denotes the number of odd departures in the first $j$ steps, then

$$
0\le \log(H^j(m)/m)=(r_j-aj)\log3+E_j,\qquad
0\le E_j\le j/(3X).
$$

Thus $S_j=r_j-aj\ge-1$ throughout $j\le k$ for large $X$. Count words by giving each bit independently probability $a$ of being 1. Under this law $S_j$ is a centered walk with increments bounded by one. A word of probability $p$ contributes exactly $1=p\,2^{k\beta}\exp(-\lambda S_k)$ to the count, with $\lambda=\log(a/(1-a))>0$.

For $S_k\in[h,h+1)$, $h=-1,0,1,\ldots$, divide the walk into three blocks of nearly equal length. The first must stay above $-1$. The last read backward must have all its partial sums below $h+2$. Conditional on both outer blocks the middle sum must lie in an interval of length one. These give a probability bound $O(k^{-1/2})\cdot O((h+3)k^{-1/2})\cdot O(k^{-1/2})$. The last factor follows from the maximum binomial atom, for example by Stirling's formula.

For the other two factors, a centered walk with variance $v>0$ started at $r\ge0$ stays nonnegative for $n$ steps with probability at most $O((r+1)/\sqrt n)$. The estimate is trivial if $r\ge\sqrt n$. Otherwise stop at the first exit from $[0,\sqrt n)$ or at time $n$. The stopped mean is $r$, so the chance of an upper exit is at most $(r+1)/\sqrt n$. Since the stopped value $Z$ lies between $-1$ and $\sqrt n+1$, its second moment is at most $1+(\sqrt n+1)(r+1)$. The stopped second-moment identity bounds the expected stopped time by this quantity divided by $v$. Dividing by $n$ bounds the chance of no earlier exit. Apply the same proof to negated increments for the final block.

Summing with weights $e^{-\lambda h}$ proves the count in (1). The dyadic series for the critical power is bounded by a constant times $\sum_{j\ge1}j^{-3/2}$, proving convergence. This still allows a single additional component.

## 3. Replace the count of carry histories with an average

This part tackles a different bottleneck, the explicit positive lower bound. I use the tested revision of Trimmed.Check at [2c3f98d389c2](https://github.com/randogelist/attack-on-stokes/commit/2c3f98d389c222d83b460e896d1293f039b49034) throughout. The original [cutoff](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/EffectiveScale.lean#L71-L96) places a geometric estimate in the exponent of 2. The [cost](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Scale.lean#L37-L41) counts many possible carry patterns separately. The following replacement uses a fixed power of 2 for the arithmetic threshold and averages the next phases after a divisible state.

**Target.** In the notation of [Pair](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Pair.lean#L16-L47), let $F$ denote the absolute primitive Fourier coefficient of the weight-$i$ slice, normalized by $2^t$, where $i+j=h$, $z3^h\ne0$ modulo $3^{h+1}$. I claim, uniformly in the length $t$, primitive frequency $z$ and the remaining parameters, that

$$
(i+1)^8 F\le R^8,\qquad R=2^{298}.
\tag{2}
$$

The constants used below are $M=1800$, $g=70$, $Q=4^{g-1}$, $L=Q^2=2^{276}$. In particular $(2M+2)L\le R/1000$.

### The two cases for a sequence of pairs

For $i\ge R$ take $n=\lfloor795i/1000\rfloor$. For $t\ge2n+2$, [coeff_paths](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Paths.lean#L135-L146) bounds $F$ by the expectation of the product of the pair dampings times the remaining coefficient. Under the uniform word average, the independent pair counts $c_v$ take values $0,1,2$ with probabilities $1/4,1/2,1/4$. The pair multiplier at index $v$ is 1 unless $c_v=1$, in which case it is $|\cos(\pi b_v/D)|$. The [reduced phases](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Reduced.lean#L47-L95) satisfy

$$
D=3^{i+1},\qquad |b_v|\le D/2,\qquad
4b_{v+1}=3^{c_v}b_v+m_vD .
\tag{3}
$$

Here $b_v$ is fixed by the preceding pairs. It is nonzero through the sampled prefix on paths with $\sum c_v\le i$. Let $B$ be the expected product of all dampings restricted to that event, with excluded paths contributing zero.

Stop at the first $u\le\lfloor i/1000\rfloor$ with $b_u\ne0$ and $4^L\mid b_u$. There are two contributions to $B$.

**No stop.** Each of the first $2M+2$ disjoint blocks of length $L$ must contain a nonzero carry. Otherwise iterating (3) and cancelling the odd powers of 3 forces divisibility by $4^L$ at its beginning. A nonzero carry has an adjacent phase of magnitude at least $D/14$ by [small_zero](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/CarryRun.lean#L103-L127). Each such phase covers at most two carries, so at least $M$ indices contract when mixed. By [sum_prodDamp_many](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Paths.lean#L208-L222) this part of the normalized expectation is at most $((1+\cos(\pi/14))/2)^M\le(99/100)^M$. The selection of those indices is allowed to depend on the path. The estimate follows by charging the reciprocal mean at each eligible index before reading its pair.

**A stop.** Freeze the prefix through the decision at $u$ and write $b_u=4^\ell s$, $4\nmid s$, $\ell\ge L$. The inequality $3^{1000}<4^{793}$ implies $\ell<0.793(i+1)$. There is room for the next $\ell$ pairs and the factors at offsets $3,\ldots,g$ after them since $u+\ell+g<n$. Discard the weight restriction and the other dampings for this upper bound. All continuations now occur with their usual probabilities. Only the phase congruence, which holds even for zero phases, will be needed.

Let $p$ count the ones in the next $\ell$ pairs. It is binomial with parameters $2\ell,1/2$. Fix the subsequent pair counts, and let $S_v$ be their sum before offset $v$. Iterating (3) modulo $D$ gives

$$
\frac{b_{u+\ell+v}}{D}
\equiv \frac{k_v}{4^v}+\frac{s3^{p+S_v}}{D4^v}\pmod1,\qquad
k_v\equiv -s3^{p+S_v}D^{-1}\pmod{4^v}.
\tag{4}
$$

No assertion that the intervening carries vanish is needed. The probability of $p>9\ell/8$ is at most $e^{-\ell/64}$ by the binomial exponential bound. On the other paths, replacing each factor by the corresponding factor at $k_v/4^v$ changes the product in absolute value by at most

$$
\frac{\pi g}{2}\left(\frac{3^{9/8}}4\right)^\ell (9/4)^g .
$$

Indeed $|s|/D\le1/(2\cdot4^\ell)$, $S_v\le2v$, and the absolute cosine is $\pi$-Lipschitz in the normalized phase. Each of the two error terms is below $2^{-50}$. Extend the nonnegative ideal product back to all $p$.

### Why there are four equally spaced phases

The law of $p\bmod Q$ has point probabilities at most $1.01/Q$. By the finite Fourier formula, the deviation relative to uniform is at most

$$
2\sum_{d=1}^{\lfloor Q/2\rfloor}|\cos(\pi d/Q)|^{2\ell}
\le2\sum_{d\ge1}e^{-\pi^2d^2}\le\frac{2}{e^8-1}<0.01.
$$

Here $\ell\ge Q^2$ and $\cos x\le e^{-x^2/2}$ on $[0,\pi/2]$. Thus an upper bound under uniform $p\bmod Q$ costs a factor of at most 1.01.

Put $e=\nu_2(s)\in\{0,1\}$ and $P_v=2^{2v-2-e}$ for $v\ge2$. The ideal phase at offset $v$ depends only on $p\bmod P_v$. This uses $\nu_2(3^{2^r}-1)=r+2$ for $r\ge1$, obtained from $3^2-1=8$ by repeated squaring. For each $v\ge3$, the four lifts from $P_{v-1}$ to $P_v$ change $k_v$ by the four multiples of $4^{v-1}$ modulo $4^v$. Indeed the first difference has valuation $2v-2$ and the multiplier $3^{P_{v-1}}$ is 1 modulo 4. Every earlier retained phase stays fixed.

On any four such phases the mean absolute cosine is at most $1/(4\sin(\pi/8))<0.654$. This maximum follows by shifting into $[0,\pi/4]$ in angle and summing the four absolute cosines. Average over the lifts in descending order $v=g,\ldots,3$ with the later pair counts still fixed. Every mixed pair supplies a factor at most 0.654. The subsequent counts are independent and mixed with probability one half, so unfreezing them gives $0.827^{g-2}$. This bound is uniform over stopping prefixes, whose probabilities sum to at most one.

Combining both cases gives the strict numerical margin

$$
5^8 B\le5^8\left[(0.99)^{1800}+1.01(0.827)^{68}+2^{-49}\right]<0.98 .
\tag{5}
$$

### Finish the coefficient induction

For $i<R$, (2) follows from $F\le1$. For $i\ge R$, if $t<2n+2$, the triangle inequality bounds $F$ by the probability of exactly $i$ ones in $t$ fair bits. This is at most $2e^{-i/40000}$ since $t\le1.59i+1$. For the long case apply the pair expansion. The probability that the pair weight $s'$ is outside $[1,0.8i]$ is also at most $2e^{-i/40000}$ by the binomial tail bound with mean $n$. These estimates follow by the exponential moment bound $\Pr(X-\mathbb EX\ge z)\le e^{-2z^2/N}$ for $N$ fair bits and its reflected version.

In the retained range the remaining index $i-s'$ is smaller, and $(i+1)/(i-s'+1)\le5$. Induction therefore costs at most $5^8 B R^8$ after multiplication by $(i+1)^8$. The exceptional term contributes at most $0.01R^8$ since $(i+1)^8e^{-i/40000}$ decreases for $i\ge R$ and the estimate holds at $R$. This proves (2).

## 4. Paying for the histogram and the inverse steps

**Keep the weight slices separate.** For $d\ge2^{500}$, put $a=\lfloor d/6\rfloor$, $b=d-a$, $w=\sqrt d\log_2 d$. Split by the weights $i,j$ of the two blocks as in [Layers](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Layers.lean#L119-L150), with $h=i+j$. Outside $|i-a/2|\le w$, $|j-b/2|\le w$ the total normalized defect is at most $16e^{-2(\log_2 d)^2}$ by the binomial tails and the bound of four times the layer size.

Inside these ranges $i\ge d/16$ and $h+1\le0.51d$, so $3^{h+1}\le2^b$. Denote the residue histogram of the length-$b$ slice by $p_{ij}$ and set $E_{ij}^2=3^{h+1}\sum_x p_{ij}(x)^2$. Retaining the individual slice in the [fiber estimate](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Energy.lean#L79-L133) gives

$$
E_{ij}^2\le3^{h+1}\binom bj+2\sum_{\operatorname{wt}(v)=j}o(v).
$$

Here $o(v)$ is the [affine offset](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Words.lean#L15-L30). In a residue fiber of size $N$, the offsets have distinct nonnegative quotients on division by $3^{h+1}$, so their sum is at least $3^{h+1}N(N-1)/2$. Summing this inequality over fibers proves the displayed formula.

For each fixed $i$, summing over the central $j$ gives $\sum_j E_{ij}^2\le(1+b)4^b$ by the [offset moment](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Block.lean#L69). There are at most $3w$ possibilities for each index. Apply [fourier_energy](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Fourier.lean#L176-L184) with the bound $2^a(16R/d)^8$ from (2) and Cauchy–Schwarz in $j$. The normalized central contribution is at most

$$
3(16R/d)^8(3w)^{3/2}\sqrt{b+1}.
$$

With the exceptional contribution included this gives

$$
2^{-d}\operatorname{err}(d)
\le 2^{2422}(\log_2 d)^{3/2}d^{-27/4}.
\tag{6}
$$

The constant follows from $8\cdot298+8\cdot4=2416$ and $3\cdot3^{3/2}\sqrt2<32$. This calculation uses the slice estimate before replacing it by a bound for the entire length-$b$ word set.

**Sum the offset geometrically.** For a good length-$p$ word every suffix of length $v$ has weight at most $3v/5+40$. The recursive offset identity gives

$$
2^{-p}o(w)\le \frac{3^{40}}2\sum_{v\ge0}(3^{3/5}/2)^v
<16\cdot3^{40},
$$

since $3^{3/5}/2<31/32$. In the [packing step](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Cap.lean#L68-L116) replace the upper bound $p3^{40}2^p$ on the offset by $16\cdot3^{40}2^p$. There are at most $p+1$ possible weights. This gives a new cap $(p+1)(16\cdot3^{40}+1)\le2^{68}(p+1)$. The lift to a large terminal representative can stay unchanged because the lengths in use exceed 40,000.

**Total loss.** Let $V_t(y)$ be the [trimmed mass](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Close.lean#L19-L39), $T=2^{528}$ and $d=\lfloor t/100\rfloor$. Substituting the smaller cap into the [free-step estimate](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Free.lean#L46-L66) and [barrier estimate](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Loss.lean#L93-L119) in the [two changes](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Rate.lean#L39-L69) gives, for $t\ge T$ and every terminal value $y$,

$$
V_t(y)-V_{t+1}(y)
\le 2^{68}(t+1)\left[2^{-d}\operatorname{err}(d)+(0.99)^{d+1}\right].
$$

For these $t$, $d\ge2^{500}$ and $d\ge(t+1)/101$. The geometric term is smaller than the right side of (6), since $d/100\ge 7\log d$ in this range. Use $101^{27/4}<2^{46}$ and $(\log_2 d)^{3/2}\le2^{15}((t+1)/T)^{1/4}$. The latter follows since $(\log_2 u)^{3/2}u^{-1/4}$ decreases for $u\ge T$ and $\log_2 T=528$. The loss per step is at most $2^{2552}T^{-1/4}(t+1)^{-11/2}$. Summing by integral comparison gives, uniformly in $y$ and $q\ge T$,

$$
V_q(y)\ge V_T(y)-2^{2552}T^{-19/4}=V_T(y)-2^{44}.
\tag{7}
$$

## 5. An arithmetic choice of the initial residue

A loss of $2^{44}$ would overwhelm the original half-unit starting guarantee. We can obtain a larger guarantee by choosing the last 90 bits of a length-$T$ word to be odd. These are the first 90 steps when growing the word backward. They obey the good-word barrier, and their legal terminals are exactly $y\equiv-1\pmod{3^{90}}$.

Put $N=T-90$ and let $S_j$ count ones among the next $j$ fair bits grown backward. By the [definition of good](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Base.lean#L10-L20), the remaining requirement is $S_j\le3j/5+4$ for every $j\le N$. The nonnegative process $(3/2)^{S_j}/(5/4)^j$ has mean one and is a martingale. At a first violation it exceeds $(3/2)^4$ since $(3/2)^3>(5/4)^5$. Stopping at that violation or time $N$ bounds the failure probability by $(2/3)^4$. By binomial symmetry at least half the words have $S_N\le N/2$. Thus the fraction satisfying both conditions is at least $1/2-(2/3)^4$.

Set $h=90+N/2=2^{527}+45$. All retained words have weight $i\le h$, so legality needs only $h$ ternary digits. Average legal mass over the classes modulo $3^h$ satisfying the 90-bit terminal condition. A word of weight $i$ imposes precisely one class modulo $3^i$, refining the initial class. Its average contribution is therefore $3^{90-i}3^i/2^T$. Thus some unit class has initial trimmed mass at least

$$
(3/2)^{90}\left(1/2-(2/3)^4\right)>2^{50}.
$$

The same lower bound holds for every representative of the class because the retained words remain legal. By (7), the full legal mass at all later depths exceeds $2^{49}$. By [reach_bounded](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Orbit.lean#L89-L105) choose a representative $4\cdot2^k$ with $k<P=2\cdot3^{h-1}$. The [projection to the inverse weight](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Orbit.lean#L173-L206) gives $W_{q+k}\ge2^{49-k}$. Finally [lower_of_frequent](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Inverse.lean#L146-L156) and [the density closure](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Close.lean#L98-L108) give

$$
\boxed{\displaystyle
\delta\ \ge\ \frac{2^{50-P}}{4\mu}\ >\ 2^{50-P},\qquad
\mu=\tfrac12\log(4/3),\quad P=2\cdot3^{\,2^{527}+44}.}
\tag{8}
$$

This is a proposed explicit improvement on the [older effective floor](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Bound.lean#L17-L49) with $T_{\rm old}=50000+\lceil4K\rceil$ and exponent $2\cdot3^{T_{\rm old}-1}$. For a direct scale comparison, the old [damping cutoff](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/EffectivePrimitive.lean#L47-L56) at order 7 uses $M=2240$ and $K'=4481$ in the [binary cutoff](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/EffectiveScale.lean#L71-L92). Its exponent already exceeds $14^{8962}$ from a single factor. The resulting cutoff exceeds $2^{528}$ before it is raised to the seventh power in the coefficient constant. The new floor still falls well short of the separate [prescribed bound](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Statement.lean#L17-L38) involving $3^{2^{34}}$.

**Verification boundary.** The [Python arithmetic checker](Arithmetic-check.py) evaluates the finite numerical margins with exact integers and fractions, including the four lifts at all 68 offsets for both possible valuations. The [Node.js sieve](Minima-sieve.cjs) computes the finite residue counts. Neither program checks the new mathematical implications in Lean. The most useful first lemma to formalize is (5), which replaces the expensive carry-pattern count. Equations (1) and (8) are paper deductions. Whether $\delta=1$ remains open here.

[Previous assembly](Delta-one-assembly.md) · [Tested positive density and revision notes](Positive-natural-density.md) · [Quantitative passes](Quantitative-density-update.md)
