# A larger explicit lower bound for the Collatz basin of 1

30 December 2026 · Research note · See [verified results and open hypotheses](Verification.md)

Let $A(X)$ count the positive integers through $X$ that reach 1 under the ordinary Collatz map. Let $\delta=\lim_{X\to\infty}A(X)/X$, whose existence is the [local Lean result](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Prefix.lean#L13-L24). A lower bound for $\delta$ measures the strength of the guarantee. The value of $\delta$ itself remains unknown.

| Input | Conclusion | Status |
|---|---|---|
| Local [effective check](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Check.lean) | $\delta\ge 4^{-3^{T-1}}/(8\ln(4/3))$ for the original $T$ | [Leaner-02 pass](https://github.com/randogelist/test/actions/runs/52811654273/job/163474830340) |
| Local proof with weighted carries and summed offsets | Same expression with $T=2^{5694}$ | [Lean verified](LayerBound.lean) · [Derivation](Weighted-carries.md) |
| Local limit and Banthia's published count | $\delta\ge 3\cdot2^{-54604}$ | §1, conditional in Lean |
| Local limit and a refinement of Banthia's construction | **$\delta>45\cdot 2^{-54590}\approx 2.66532\cdot10^{-16432}$** | Conditional in Lean, see §8 |

The last row is a proposed improvement by a factor of 245,760 over the direct deduction. It requires the intermediate estimates in Rahil Banthia's [*Counting fast Collatz trajectories in an open interval*](https://github.com/anotb/collatz-density/blob/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1/k4/interval.tex). The external project uses a different Lean version. Its refined families have not been constructed in the local proof. The verified implication in §8 works from explicit family hypotheses. No optimality claim is intended.

## 1. What follows immediately

Write $H(X)$ for the number of **odd** successful starts through $X$. Since the first step from $2n$ is $n$,

$$H(X)=A(X)-A(\lfloor X/2\rfloor),\qquad H(X)/X\longrightarrow\delta/2.$$

Banthia's [definition of $D$](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37Statement.lean#L15-L24) counts a subset of the odd hits in $(N/3,N)$ with two time limits. The [published theorem](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37RidgeBridge.lean#L15-L20) gives $D(N)\ge N/2^{54604}$ for $N\ge4$. Hence

$$6n/2^{54604}\le H(6n)-H(2n).$$

Divide by $n$ and pass to the limit to obtain $6/2^{54604}\le 2\delta$. This uses only the final count and the local limit. Everything below concerns a stronger claim.

## 2. Ingredients retained from the interval proof

Use Banthia's [inverse-word construction](https://github.com/anotb/collatz-density/blob/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1/k4/interval.tex#L182-L285), with $N\ge 2^{300000}$. A forward shortcut halves even inputs and takes odd inputs to $(3x+1)/2$. The inverse letters are $z\mapsto 2z$ and the marked letter $z\mapsto(2z-1)/3$ when integral. Put $b(w)=3^{m(w)}2^{-|w|}$, where $m$ counts marks. For an inverse path from $s$ to $z$ one has $s=b(w)z+a(w)$ with $a(w)\ge0$. We use these facts from the paper.

* Each source $y$ in a finite set $S$ reaches 1. It is odd, at least $2^{14233}$, and all later odd values are smaller than that threshold.
* At every such $y$, the distinct valid prefixes $u$ have $\sum_u b(u)\ge2^{-19797}$, $m(u)\le6881$, and $2^{-292}\le 3^{20410} b(u)\le 2^{55}$.
* Choose one valid continuation $w$ per $(y,u)$ with length 34,743 and 531 marks. Its endpoint $t$ is passing, lies in $[2^{80427},2^{80818})$, and satisfies $t\equiv a_0=231286882018804460\bmod 3^{37}$. The address is part of [TerminalWord](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37Long.lean#L16-L24). Section 3 specifies the fixed blocks to retain in choosing these words.
* At each $t$, the visits proposition supplies distinct valid words $v$ with $\sum_v b(v)\ge3/2^{120}$, $t<b(v)N\le5t/2$ and $0\le a(v)\le1$. Their endpoints $x$ are odd and meet both deadlines by the [time comparison](https://github.com/anotb/collatz-density/blob/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1/k4/interval.tex#L285-L333). We retain the same words, parameters and deadlines.

For the source and prefix estimates we change only the numerical upper bound on the exceptional fraction. The next section explains why the restriction on $w$ preserves the available fraction.

## 3. Preserve the word boundaries

The construction in [Swift.full](https://github.com/anotb/collatz-density-visits/blob/8db39f483552452447c1ced26f0e5463b4777365/D37SwiftFull.lean) and [combine](https://github.com/anotb/collatz-density-foundation/blob/b14a241be34ab9e6a268d5033f3924760f447c22/Level/Five/GateNarrowHeaderBase.lean) supplies a length-4763 word with 50 marks for every unit numerator modulo $3^{87}$. It actually supplies a concatenation with the following fixed pairs of length and mark count, in this order.

$$
(185,4),\ (179,6),\ (287,7),\ (630,7),\ (846,8),\ (965,9),\ (1671,9).
$$

Indeed the base case supplies the first pair and each use of combine appends its new word. The six appended sizes are the [six coverage statements](https://github.com/anotb/collatz-density-visits/blob/8db39f483552452447c1ced26f0e5463b4777365/D37SwiftBook.lean). This is information from the construction of the witnesses. The abstract statement of Full omits it.

To retain this information, restrict the allowed final 4763 letters in the [entrance construction](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37LongEntrance.lean) to exactly that class. For each compatible numerator choose a structured representative as just proved. In the transfer, each such numerator pairs with each good address $z$ having the fixed low 37 digits. Reduction of $2^{4763}s=n(w_{\rm end})+3^{50}z$ modulo $3^{87}$ recovers the numerator class, hence its chosen word. Then $z$ is recovered at the required precision. This is the same injective count. For higher lifts the word is held fixed and the lift coordinate undergoes the same invertible affine map. Thus the original bounds for all widths hold for the restricted set. The [subsequent estimates](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37SummitEntrance.lean) use just these width bounds and the block geometry. The [final concatenation](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37SummitOpen.lean) places 481 marks in the first $60\cdot37+8\cdot3470=29980$ positions and appends the chosen structured word. Both the total length and total marks are unchanged. This restriction is made **before** choosing the exceptional set.

## 4. Keep more of the source mass

For the restricted construction retain the output exponent 1,602,896 from [Summit.uniform](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37SummitEntrance.lean) before the weakening to 1,602,400. For each nonzero low digit its failing fraction $f$ satisfies $f^{65536}2^{1602896}\le1$. Therefore the combined unit fraction is at most $f_0=0.727868/2^{24}$. This follows by raising to the power 65,536, done with integers in [verify.py](verify.py).

Apply the [same five passes](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37RelayOpen.lean) starting with that smaller cap. At each pass use $f_i=q_i f_{i-1}^2$ with the [rational coefficients](https://github.com/anotb/collatz-density-pairs/blob/324fc1d7c4b9c81da40908e73bdc0077183e664f/D37Stage.lean)

$$q=(1.350728,\ 1.557629,\ 1.998978,\ 2.713993,\ 3.625490).$$

This gives $2^{762}f_5<1.09174$. The [mass and aperture inequalities](https://github.com/anotb/collatz-density/blob/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1/k4/interval.tex#L656-L679) and [source price proof](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37RidgeCull.lean) give, with $s=2^{771}\sum_{y\in S}1/y$,

$$
s\ \ge\ \frac{2^{16}}{1.04}
\left(0.000342-2^{753}\frac{2}{3}\,0.190476 f_5\right)
>4.48868 .
$$

Indeed the total ticket mass is at least 0.000342, every rejected residue costs at most $2^{753}0.190476/3^{8972}$, and each retained ticket is at most $1.04\cdot2^{755}/y$. Keep the suffix weight $3^{531}/2^{34743}$ exactly and put $z=s\,3^{531}/2^{841}$. The rational calculation gives $z>55/8$. Thus

$$
\sum_{y,u}\frac1{t(y,u)}
\ge \sum_y \frac1y\sum_u b(u)b(w)
\ge z\,2^{-54470}.
$$

## 5. Disjointness by a finite return test

Suppose two constructions reach the same $x$. The last odd entry at least $2^{14233}$ is determined by the forward orbit of $x$, so $y$ and the time of its occurrence are the same in both constructions. Reading that finite shortcut path backwards gives one fixed word. Both prefixes $u$ and $u'$ are initial segments of that word. If their lengths agree, the prefixes agree. We chose a single $w$ for this pair and the remaining segment $v$ is forced. For unequal lengths let $u'$ be the longer prefix. Write $d=|u'|-|u|\ge1$ and $m=m(u')-m(u)$. The scale range in §2 gives

$$
2^{-347}\le b(u')/b(u)=3^m2^{-d},\quad d\le347+\lfloor m\log_2 3\rfloor.
$$

At every corresponding boundary of the two continuations, the two positions on the common path differ by $d$ letters and $m$ marks. This follows by adding the same partial lengths and mark counts from §3 to the two prefixes. If $d$ fits into the block starting at the earlier position, the intervening segment has at most that block's marks.

| Bound on $m$ | Bound on $d$ | Block used at the earlier boundary | New bound on $m$ |
|---:|---:|---|---:|
| 6881 | 11253 | entire continuation | 531 |
| 531 | 1188 | final 1671 letters | 9 |
| 9 | 361 | block of 630 letters | 7 |
| 7 | 358 | end of continuation | 7 |

Consequently the segment between $t$ and $t'$ would be a nonempty inverse word of length at most 358 with at most seven marks, returning to the same address $a_0\bmod 3^{37}$.

**Finite check.** [returns.cpp](returns.cpp) rules this out. Starting at the address modulo $p=3^{37}$, the unmarked operation doubles the residue modulo $p$. A marked operation is possible only for $2r\equiv1\bmod3$ and gives $(2r-1)/3$ modulo $p/3$. Thus each mark loses one trit. The code tests all lengths with zero to three marks, and stops the first part immediately after the fourth mark. It stores the shortest length for each resulting residue modulo $3^{33}$. A shorter stored prefix can only enlarge the possible return set.

From the other endpoint, enumerate every forward word with at most three marks and length at most 354 modulo $3^{33}$. The branches are $x/2$ and $(3x+1)/2$ in this odd modulus, ignoring parity. This includes every genuine orbit. Compare each resulting state with the stored residues, requiring combined length at most 358. All arithmetic on residues fits in unsigned 64-bit integers. Hash collisions are resolved by comparing the full residues.

The [run](return-log.txt) produced 12,531,424 distinct midpoints. The only matches had minimum combined lengths 571 and 610. No return met the length bound. This proves disjointness subject to that finite computation.

## 6. Optimized count and density

For each $(y,u)$, the bound $b(v)\le5t/(2N)$ gives at least $6N/(5\cdot2^{120}t)$ starts. By disjointness and §4,

$$D(N)\ge (6/5)z\,2^{-54590}N>2^{-54587}N.$$

This handles $N\ge2^{300000}$. For $4\le N\le2^{300000}$, Banthia's [ridge_finite](https://github.com/anotb/collatz-density-sources/blob/719847ffd93bd207f18332e17a23322ec017222e/D37RidgeBase.lean) gives an even stronger denominator $2^{30022}$ with the same clocks.

For the asymptotic result keep reciprocal weights. Since $t=b(v)x+a(v)$, every $x$ satisfies $1/x\ge b(v)/t$ and $x\ge (2/5)(1-1/t)N>\alpha N$ for $\alpha=0.399999$. It follows that

$$
\sum_{\substack{\alpha N<x<N\\x\ {\rm odd},\ x\ {\rm reaches}\ 1}}\frac1x
\ge 3z\,2^{-54590}.
$$

Partial summation using $H(X)=(\delta/2)X+o(X)$ makes the left side converge to $(\delta/2)\ln(1/\alpha)$. For example, the boundary terms cancel in the limit and the integral of the error divided by $t^2$ is bounded by $\ln(1/\alpha)\sup_{t\ge\alpha N}|H(t)/t-\delta/2|$. Endpoint rounding costs $O(1/N)$. Since $\ln(1/\alpha)<0.9163$, the result is

$$
\boxed{\delta\ \ge\ \frac{6z}{\ln(1/\alpha)}2^{-54590}
\ >\ 45\cdot2^{-54590}\ >\ 2^{-54585}.}
$$

The first strict inequality uses $6(55/8)>45(0.9163)$. A Taylor lower bound on $\exp(0.9163)$ verifies the logarithm inequality in [verify.py](verify.py).

## 7. A shorter target for Lean

For $N=36n$, split the odd hits into $(14n,24n]$ and $(24n,36n]$. Replacing $1/x$ by the reciprocal of each left endpoint bounds the sum from above. Multiply by $168n$ to get

$$
108n\ \le\ 2^{54585}\left(5H(24n)+7H(36n)-12H(14n)\right)
$$

for all sufficiently large $n$, since $168\cdot3z>108\cdot32$. The right side divided by $n$ tends to $102\cdot2^{54585}\delta$. Thus even this discrete inequality suffices for $\delta>2^{-54585}$. The [checked implication](IntervalLimit.lean) separates the limiting step from the outstanding finite estimates.

## 8. Lean verification with a shorter collision argument

The [checked implication](RidgeRecords.lean) avoids the full search of §5. It assumes that the structured families with the properties in [Families](RidgeAssembly.lean) at rate $1$ and [Records](RidgeRecords.lean) exist for every sufficiently large $N=1000000n$. In particular, different input triples must give different histories, which record the endpoint, source time and prefix length. The endpoint alone does not have to determine a history.

By [the block argument](RidgeGap.lean), colliding histories of different prefix lengths have $1\le d\le358$ and $0\le m\le7$. The inverse offset $B$ has $B\le3^m2^d$. For $1\le d\le24$ and $0\le m\le7$, the residue of $2^d a_0$ lies outside the interval starting at the residue of $3^m a_0$ of length $3^m2^d$ modulo $3^{37}$. These 192 comparisons are proved in [RidgeShort](RidgeShort.lean) by ordinary Lean reduction. A remaining collision must have $d\ge25$.

At each source discard every longer prefix that could collide with a shorter one. Fix the shorter prefix $u$. Its continuation has a fixed terminal $t$. At distance $d$ the endpoint of the longer prefix is determined by $34743-d$ forward shortcut steps from $t$. Thus for this $u$ at most one longer prefix occurs per gap. The cost charged to $u$ is bounded above by

$$
b(u)\sum_{d=25}^{\infty}3^7\,2^{-d}=b(u)\frac{2187}{2^{24}}.
$$

[RidgePrune](RidgePrune.lean) proves this by finite telescoping and a union bound. Overcounting discards is harmless. Put $r=1-2187/2^{24}$. The retained triples give distinct starts and their prefix mass is at least $r$ times the original mass. The verified numerical inequality is

$$
r\cdot 4.48868\cdot3^{531}/2^{841}\ \ge\ 6.874.
$$

The harmonic lower bound now has coefficient $3\cdot6.874$ in place of $3z$. This still suffices since $6\cdot6.874 > 45\cdot0.9163$. The theorem `improved_of_construction` uses [HarmonicLimit](HarmonicLimit.lean) for the limit step. The existence of families with these strengthened properties remains an assumption. The longer search in §5 is separate and its output is never used by the Lean proof.

## Reproduction and limitations

Run Python 3 on [verify.py](verify.py) and compile [returns.cpp](returns.cpp) with a C++17 compiler at optimization level 3. The latter uses one thread and a 128 MiB table. Both programs return success only if their respective checks pass. The numeric checks do not prove the imported theorems, the structured-word restriction or the passage to the density limit. See [Verification.md](Verification.md) for the Lean checks and the exact boundary of the conditional result.
