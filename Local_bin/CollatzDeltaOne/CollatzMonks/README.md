# Positive density and the two CollatzMonks criteria

**31 December 2026 · PositiveDensity and JointAssessment at `8a8e0ebd0dd7`**

Both reductions still need an arithmetic estimate. This note identifies the exact limit of the smallest normalized R4 product and explains how strict positivity removes one of the two possible roots.

## Start from the proved positive natural density

Let $A(N)$ count the positive starts through $N$ whose ordinary orbit eventually reaches 1. The [checked starting theorem](../CollatzDeltaOne/Positive/Trimmed/main.lean) is `CollatzDeltaOne.Positive.Trimmed.main`. In the notation of both passes it states

$$
\boxed{\quad \exists\,\delta_1\in(0,1]\quad s_N:=A(N)/N\longrightarrow\delta_1.\quad}
$$

The [primary Lean module](PositiveDensity.lean) obtains both facts from this one theorem. It leaves the numerical value of $\delta_1$ free. No explicit density floor is needed.

For $B(T,N)$ equal to the number of $3i+2$, $0\le i<N$, still missing 1 through ordinary time $T$, put

$$
F(N,T)=s_N^2\,\frac{B(T,N)}N.
$$

The density theorem does two separate jobs.

1. **Existence** identifies the same limit at $N$ and $2N$. The parity identity proved below gives $\min_T F(N,T)=s_N^2(1+s_N-2s_{2N})\to\delta_1^2(1-\delta_1)$.
2. **Strict positivity** excludes the root $\delta_1=0$. If $F(N,T)$ can be arbitrarily small at arbitrarily large $N$, its limiting minimum must vanish. The only remaining root is $\delta_1=1$. The checked component theorem then gives ordinary Collatz for every positive start.

**The open estimate is `SmallProduct`.** For every $\varepsilon>0$ and every lower cutoff $L$, find $N\ge\max(1,L)$ and $T$ for which $A(N)^2B(T,N)<\varepsilon N^3$. This allows arbitrarily slow decay. It uses the eventual count $A$, which makes the estimate analytic. A finite version with a fixed deadline appears below.

The primary module gives a direct conditional derivation from this estimate and a converse. The source includes the exact minimum at each positive cutoff, the limit, and the links to both Monks passes. Neither pass supplies the estimate itself.

## Native checks on Leaner-02

The [Test requests](https://github.com/randogelist/test/commit/1fb61e9ca07ffa581cbe3483b97cb7ab6a63554c) pin [source 8a8e0ebd0dd7](https://github.com/randogelist/attack-on-stokes/commit/8a8e0ebd0dd79f9009437d998e9be0f7e3d22864). Both module targets returned exit code 0 in [run 53028931121](https://github.com/randogelist/test/actions/runs/53028931121).

| Target | Native result | What the source establishes |
|---|---|---|
| [PositiveDensity](PositiveDensity.lean) | [Built](https://github.com/randogelist/test/actions/runs/53028931121/job/164200351728) | `anchor`, `parity`, `minimum_product`, `product_limit` and `SmallProduct ↔ OrdinaryCollatz` |
| [JointAssessment](JointAssessment.lean) | [Restored](https://github.com/randogelist/test/actions/runs/53028931121/job/164200351706) after a [successful build](https://github.com/randogelist/test/actions/runs/53028412082/job/164198637450) | `CX_arith ↔ Relaxed`, the linear obstruction and the exact threshold for the OneCX exceptions |

The first run built JointAssessment. PositiveDensity needed a [one-line correction](https://github.com/randogelist/attack-on-stokes/commit/8a8e0ebd0dd79f9009437d998e9be0f7e3d22864) to express the successor index consistently. JointAssessment was unchanged. Each successful build reported eight axiom lists containing only `propext`, `Classical.choice` and `Quot.sound`. These native work checks do not include an independent kernel replay. The quantitative residue comparison and fixed-deadline calculation below are paper arguments outside the two modules.

## Inputs from earlier Leaner runs

| Target | Exact build and source | Theorem read from source |
|---|---|---|
| OneCX | [Leaner 01](https://github.com/randogelist/test/actions/runs/53024078036/job/164184255191) · [e2ed75a2b75b](https://github.com/randogelist/attack-on-stokes/blob/e2ed75a2b75bb5dc7da0238b241602d61593b07b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Monks/OneCX/main.lean#L9-L31) | `main` takes `CX_arith`. `arith_iff_collatz` proves the converse as well. |
| R4 fix1 | [Leaner 02](https://github.com/randogelist/test/actions/runs/53024947227/job/164187129553) · [191e95636186](https://github.com/randogelist/attack-on-stokes/blob/191e956361869092aa8f99509068868521572442/Local_bin/CollatzDeltaOne/CollatzMonks/R4/main.lean#L5-L16) | `main` takes `R3.Nonvanishing` and `Relaxed`. `sparse_iff` has no density premise. |
| Earlier PrimeTransfer | [Leaner 02](https://github.com/randogelist/test/actions/runs/52855600940/job/163624051085) · [9bd5072857da](https://github.com/randogelist/attack-on-stokes/blob/9bd5072857da62ddd4be90df4155fc328262c1ff/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Component/OrdinaryGap.lean#L63-L92) | `Component.ordinary_iff` proves that density one is equivalent to ordinary Collatz. `explicit_gap` rules out even a single exceptional start when the limit is one. |

All three terminal records show attempt 1, build phase, exit 0. The linked jobs record the source bindings and axiom reports. The reports list `propext`, `Classical.choice` and `Quot.sound`. A premise in a theorem type does not appear in that list. From the OneCX commit to the R4 commit only files under `CollatzMonks/R4` changed. From the earlier PrimeTransfer commit the package gained the Monks modules, the Lake registration and notes, with no change to the earlier package Lean sources.

Let $A(N)$ count eventual ordinary successes in $[1,N]$. The [limit theorem](../CollatzDeltaOne/Prefix.lean) gives $A(N)/N\to\delta_1$ with $0\le\delta_1\le1$. [Trimmed.main](../CollatzDeltaOne/Positive/Trimmed/main.lean) adds strict positivity. [OneCX.positive_density](../CollatzDeltaOne/Monks/OneCX/Spine/Discharge.lean) exposes the latter theorem. The [R3 bridge](../CollatzMonks/R3/Spine/Native.lean) identifies the orbits and the inclusive count via the exclusive cutoff $N+1$. Hence the remaining R4 density argument is exactly

~~~lean
CollatzMonks.R3.nonvanishing_of_native
  CollatzDeltaOne.Monks.OneCX.positive_density
~~~

Since `power_of_collatz` and `relax` supply the reverse implication, `Relaxed` is equivalent to full Collatz after this substitution. The same holds for `CX_ARITH_POWER` by `power_iff`. The alternate `of_growth` route does not avoid this. Positivity gives $A(N)\ge cN$ eventually for some $c>0$, contradicting `SmallBasin`, but `of_growth` still takes `CX_ARITH_POWER`.

## How much remains in R4?

Write $P(i)=3i+2$, and let $B(T,N)$ count the indices $0\le i<N$ for which $P(i)$ misses 1 through ordinary time $T$, including time zero. Define $B_*(N)=\min_T B(T,N)$. A finite prefix has a last first hit among its eventual successes, so this minimum counts exactly the permanent failures. No computable bound on that time is required.

**Exact parity identity.** The even starts through $2N$ account for $A(N)$ successes. Each odd start $2i+1$ reaches $P(i)$ in two steps. The start 1 also has the same eventual outcome as $P(0)=2$. Therefore

$$
B_*(N)=N+A(N)-A(2N),\qquad
\frac{B_*(N)}N\longrightarrow 1-\delta_1.
$$

In particular the best possible normalized R4 product satisfies

$$
\lim_{N\to\infty}\min_T\frac{A(N)^2 B(T,N)}{N^3}
=\delta_1^2(1-\delta_1).
$$

[Relaxed](../CollatzMonks/R4/Spine/Power.lean) asks for $A^2B\le N^{11/5}$ at arbitrarily large cutoffs, hence $B=O(N^{1/5})$ there. [Sparse](../CollatzMonks/R4/Spine/Gap.lean) asks for $k B^9<N^2$ at arbitrarily large cutoffs for each positive $k$. The earlier component result means one can dispense with both exponents. It suffices to prove

$$
\boxed{\quad\forall k\ge1,\ \forall L,\ \exists N\ge L,\ \exists T,\quad k B(T,N)<N.\quad}
$$

Indeed $B_*\le B$ then forces $1-\delta_1=0$. Conversely full Collatz gives $B=0$ at some finite deadline for every prefix. Equivalently, if a start $n>0$ fails, the checked component estimate gives $1-\delta_1\ge 1/(Cn)$ for a fixed positive $C$. Thus for all sufficiently large $N$ and **every** $T$,

$$
B(T,N)\ge N/(2Cn).
$$

This is a linear lower obstruction. The cutoff may depend on $n$. The [companion module](JointAssessment.lean) takes a second route through the checked [fixed progression theorem](../CollatzDeltaOne/PrimeTransfer/Progressions/Progression.lean) to obtain the qualitative linear obstruction and the boxed criterion.

## Why the OneCX difference test does not provide the upper bound

Take the [actual exception set](../CollatzDeltaOne/Monks/Spine/Statement.lean) $E(J,N,T,R)$. Its input set $S$ consists of indices with $P(i)$ witnessed by time $T$. For $h\ge1$ with $Jh\le N$, let $L_h$ consist of left indices in $S$ with some partner $i+qh\in S$, $1\le q\le J$. The [packing lemma](../CollatzDeltaOne/Monks/Spine/Packing.lean) gives $J(|S|-|L_h|)\le2N$.

As soon as $J|S|\ge4N$, **every** such $h$ passes the partner threshold $J|L_h|\ge N$. Consequently with $M=\lfloor N/J\rfloor$,

$$
E(J,N,T,R)=\{1\le h\le M:3\nmid h,\ h\text{ misses 1 through }R\}.
$$

For a fixed integer $J>4/\delta_1$, every sufficiently large $N$ admits such a $T$ since the eventual success fraction on $P$ tends to $\delta_1$. For any other $T$ the exception set is contained in the right hand side. For fixed $N$ a sufficiently late $R\ge T$ exhausts the eventual successes of $h\le M$. Thus the original order of quantifiers gives the exact equality

$$
\max_T\min_{R\ge T}|E(J,N,T,R)|
=U(M):=\#\{1\le h\le M:3\nmid h,\ h\text{ never hits 1}\}.
$$

The companion module's `exact_threshold` states the corresponding threshold equivalence for some fixed positive $J$ at all large $N$. The independent [lower inclusion](../CollatzDeltaOne/Monks/Spine/Contradiction.lean) is already in OneCX. The upper inclusion uses finite exhaustion only.

Now $U(M)\ge B_*(\lfloor(M+1)/3\rfloor)$ by taking $h\equiv2\bmod3$. If $\delta_1<1$, this alone forces a linear number of exceptions at the dense deadline, while `CX_arith` requires fewer than $2^m/k=N^{1/4}/k$ at unbounded $N=16^m$. Nothing in the packing argument transfers a hit of the two endpoints into a hit of their difference.

## A quantitative comparison at the same deadline

**Paper deduction, outside these two Lean modules.** For a dense input as above, any output deadline $R$, and $K=\lfloor(M+1)/3\rfloor$, the existing word estimate gives, for each fixed integer $p\ge1$,

$$
\left|\ |E(J,N,T,R)|-2B(R,K)\ \right|
=O_p\!\left(M/(\log M)^p\right).
$$

The implied constant is independent of the deadline. Here is the argument, including the extension from the class 2 calculation to the other residues.

1. Let $C_r$ count the misses through $R$ in $[1,M]$ in class $r\bmod3$, and set $D=C_0+C_1+C_2$. Then $|E|=C_1+C_2$ and $B(R,K)=C_2$. It suffices to bound $3C_r-D$ for $r=1,2$.
2. Choose $t\ge1$, $P_t=3\cdot2^t$, $Q=\lfloor M/P_t\rfloor$. For $a=1,\ldots,P_t$ consider the $Q$ starts $a+kP_t$ with $0\le k<Q$. All have the same first $t$ shortcut parity bits. If $b$ are odd, [the endpoint formula](../CollatzPrefixCount/Spine/Periods.lean) is $y_a+3^{b+1}k$ with $y_a=H^t(a)<2\cdot3^{b+1}$. These steps cost $t+b$ ordinary steps.
3. For $n>2^t$ there is no hit through this segment, since $H^j(n)\ge n/2^j$ and skipped ordinary values are even. The miss is therefore a function of $b$ and the endpoint alone. It is automatic for $R<t+b$, and otherwise tests the endpoint for $R-t-b$ more steps. Replacing $y_a$ by $v=y_a\bmod 3^{b+1}$ changes a row sum by at most one, as the row shifts by at most one site. Use any consistent mark at endpoint zero. In the signed count with weight $3\mathbf1_{n\equiv r}-1$, the incomplete period, small starts and row shifts cost at most $2P_t+2\cdot2^t+2P_t\le5P_t$ in total.
4. For fixed $(b,v)$ the [parity bijection and countClass_eq](../CollatzUniformPrefixBound/Spine/Parity.lean) count starts of residue $r$ in one period by $f_b(2^t v-3^b r)$, where $f_b$ is the [offset frequency](../CollatzUniformPrefixBound/Spine/Words.lean) modulo $3^{b+1}$. Put $u=2^t v-3^b r$. Subtracting the full count from three times this class count gives $2f_b(u)-f_b(u+3^b)-f_b(u+2\cdot3^b)$. This calculation holds for each $r$. Multiplication by $2^t$ permutes the residues modulo $3^{b+1}$. The sum of the absolute discrepancies over $(b,v)$ is bounded by the package's $\mathrm{err}(t)$. Multiply by the common row sums, each between 0 and $Q$.
5. This gives $|3C_r-D|\le Q\,\mathrm{err}(t)+5P_t$. By [joint_of_primitive](../CollatzUniformPrefixBound/Spine/Joint.lean) and [primitive_decay](../CollatzUniformPrefixBound/Spine/Primitive.lean), $\mathrm{err}(t)\le L_p 2^t/t^p$. Taking $t=\lfloor(\log_2 M)/2\rfloor$ for large $M$ and subtracting the class 1 and class 2 identities proves the comparison.

Exhausting the successful starts at fixed $M$ now yields

$$
\lim_{N\to\infty}\frac{\max_T\min_{R\ge T}|E(J,N,T,R)|}{N}
=\frac{2(1-\delta_1)}{3J}\qquad(J>4/\delta_1).
$$

The residue error tends to zero after division by $N$ even if the common main term is positive. Improving that error alone cannot force the main term to vanish.

## One concrete target for further work

There is also a version without a search over deadlines. Write $A_s(X)$ for successes through ordinary time $s$. For $T\ge1$ parity gives the exact finite identity

$$
B(T,N)=N+A_{T+1}(N)-A_{T+2}(2N).
$$

At $T=0$, add 1 to the right for $N\ge1$ because 1 starts at the target. For $N=2^m$, use $T=8m$. Both ordinary deadlines eventually exceed $c\log X$ for some $3/\log(4/3)<c<8/\log 2$, at their respective cutoffs $X=N,2N$. Assuming the separate ordinary clock law that the witnessed ratio tends to the eventual density at every such coefficient, comparison with eventual counts squeezes both ratios to $\delta_1$. Thus

$$
\lim_{m\to\infty} B(8m,2^m)/2^m=1-\delta_1.
$$

This deduction uses the separate clock result on the older base `2c3f98d389c2`. The two modules here neither import that clock nor depend on it. This deadline differs from the shell clock in [R5](R5/Spine/Shell.lean).

**A fully finite version that uses positivity.** Put $N_m=2^m$, $b_m=B(8m,N_m)$ and $w_m=N_m-b_m$. The clock law gives $w_m/N_m\to\delta_1>0$. Hence

$$
\frac{w_m^2 b_m}{N_m^3}\longrightarrow\delta_1^2(1-\delta_1).
$$

It would suffice to prove that for every $k\ge1$ there is $m\ge k$ with $k w_m^2 b_m<N_m^3$. All three counts in this test are finite. The deadline must stay prescribed here. If it were free, choosing $T=0$ would make the witnessed factor zero and the test vacuous. The clock law and positive natural density together rule out that escape in the limit. The question of vanishing remains open.

One possible shortcut fails for a specific reason. The [uniform minimum tail](../../CollatzUniformPrefixBound/CollatzUniformPrefixBound/main.lean) bounds the share of orbits staying above $Y$ forever by $K_0Y^{-0.05001}$. If $n$ were the least failure, all failures would stay above $n-1$. Combining this with the component gap gives only

$$
1/(Cn)\le1-\delta_1\le K_0(n-1)^{-0.05001}.
$$

The two bounds are compatible for large $n$. Sending $Y$ beyond the least failure loses the inclusion on which the upper bound depends.

## Checks and scope

[finite_checks.py](finite_checks.py) checked 96 finite parity identities, 29,652 dense packing instances and the three starting-residue histograms through word length 11. At $N=4096$, $J=16$, $T=96$, there were 2,455 witnessed indices. The exception count matched the count of unresolved units through 256 at all six tested output deadlines, falling from 38 at $R=96$ to zero at $R=160$. These are finite checks.

An additional 8,190 abstract parity assignments checked the normalized minimum exactly with rational arithmetic, including mixed labels. These assignments test the algebra only.
