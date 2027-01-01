# Collatz density via several source weightings

For the ordinary Collatz map let $A(n)$ count positive starts through $n$ that reach 1, and let $\delta_1=\lim A(n)/n$. The bounds below differ in what has been checked in this package.

* [NarrowBound.natural_density](../../CollatzDeltaOne/PrimeTransfer/Prices/NarrowDensity.lean) gives an **unconditional local Lean proof** of
  $$\delta_1>10^{-10^{59713633576152076177}}>10^{-10^{10^{20}}}.$$
  The exact bound is $\delta_1\ge 2.544\,\mathrm{floorAt}(125154000015821125143)$. Expanding [floorAt](../../CollatzDeltaOne/Positive/Spine/Close.lean) and [drift](../../CollatzDeltaOne/Spine/Statement.lean), this reads
  $$\delta_1\ge\frac{0.318}{\log(4/3)}\,2^{-2\cdot3^{125154000015821125142}}.$$
  The theorem also identifies the natural density as the limit of the counts through $X$ divided by $X$. [Leaner replay](https://github.com/randogelist/test/actions/runs/53103715146/job/164442210752) at [01835d4](https://github.com/randogelist/attack-on-stokes/commit/01835d4ce893807f0c3624b101b160a1c5f1c868) from the [pinned request](https://github.com/randogelist/test/blob/9e19ae5ddc71215257145443f2cb2408df35df61/requests/collatz-prices-r54-e02-01835d4ce893.json). The seven declarations printed by `NarrowDensity.lean` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* At stride 34, [the fixed-radix calculation](https://github.com/randogelist/attack-on-stokes/blob/75397d9d02fb4cfa20825075c57763894f198547/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Prices/RefinedDensity.lean) gave $N=59713636616628236100$. [Leaner replay](https://github.com/randogelist/test/actions/runs/53103317038/job/164440975993).
* The [stride-100 proof](../../CollatzDeltaOne/PrimeTransfer/Prices/RefinedDensity.lean) gave $N=257645490915111066972$. [Leaner replay](https://github.com/randogelist/test/actions/runs/53101567063/job/164435583995) at [61ae4ee](https://github.com/randogelist/attack-on-stokes/commit/61ae4eeb232982d9917a41a483b0ba0583106484).
* The [previous Leaner check](https://github.com/randogelist/test/actions/runs/53097403862/job/164422464670) gave $N=7729364726909549429586$ in $10^{-10^N}$. The new exponent is smaller by a factor of about 129.
* The earlier [ShortPaths.natural_density](../../CollatzDeltaOne/PrimeTransfer/Prices/Unconditional.lean) gives an **unconditional local Lean proof** of
  $$\delta_1>10^{-10^{6489047630161597957969656}}.$$
  The stronger exact inequality is $\delta_1\ge 2.544\,\mathrm{floorAt}(45\cdot 2^{78}+7)$. Lean also proves a strict improvement over the previous local result. [Leaner replay](https://github.com/randogelist/test/actions/runs/53092392965/job/164406771077) at [377c5b8](https://github.com/randogelist/attack-on-stokes/commit/377c5b84a372f8af2b93de03cd6114aed5e0135c) from the [pinned request](https://github.com/randogelist/test/blob/5aa9bcbe0477519e4d90166bd2f3231ad86109e7/requests/collatz-prices-r34-e01-377c5b84a372.json). The three printed theorems use only the standard axioms.
* Combining [Banthia's interval count](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/IntervalSolution.lean#L12-L15) with existence of the density gives $\delta_1\ge 3/2^{38053}$. This mathematical deduction uses the published theorem. The local [interval transfer](../../CollatzDeltaOne/PrimeTransfer/Prices/IntervalTransfer.lean) takes the finite count as input because the two projects have different toolchains.
* The earlier [Weighted.natural_density](../../CollatzDeltaOne/Positive/Windows/Weighted/Density.lean) proves $\delta_1>10^{-10^{10^{25}}}$ without hypotheses. [Leaner replay](https://github.com/randogelist/test/actions/runs/53082764992/job/164376207511) at [a0ffa2c](https://github.com/randogelist/attack-on-stokes/commit/a0ffa2ce4eb447f46c082a90d5696a9e578ab6db). The sharper expression is $2.544\,\mathrm{floorAt}(60\cdot 2^{78}+3)$. The proof weights central errors by prefix mass, averages over a complete period, then pays the remaining error from the largest previous average. The retained reserve is $0.318$.
* [Prices.paper_density](../../CollatzDeltaOne/PrimeTransfer/Prices/Paper.lean) proves the **conditional** estimate
  $$\delta_1>1.54281805130709276\cdot 2^{-36840}\approx1.75095284606\cdot 10^{-11090}.$$
  This keeps the exact rational source yield $X(X/H)^{32}$ with $H=8.508432619107$ through the final division. The earlier [Prices.density](../../CollatzDeltaOne/PrimeTransfer/Prices/Endpoint.lean) rounded the yield first and obtained $a=1.54281805\cdot2^{-36840}$ from aggregate hypotheses. Both statements concern the ordinary Collatz count. The larger value is still conditional on the inputs below.

## Iterating the odd step

[Chain.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Chain.lean) allows $d$ odd predecessors. Fix $s,b>0$ with $bd\ge s$, put $T=3^s$ and $q=3^b+4$. For a suitable unit $x$, the proof represents every $x2^j$ with $0\le j<2Tq^{d+1}$ modulo $3T^2$ by a start reaching 4. This range covers every unit class.

Write $j=2Tqm+r$. At precision $3(3T)^2$, take the representative of $p2^{6Tm}$ supplied by the preceding stage. Choose $k<4T$ so that $3x+1=2p2^k$ and $x(q-3)\equiv1\bmod T$. The linearization of $4^T$ described below lets us append $k$ doublings, one odd predecessor and $r$ doublings. The bound on the resulting path is $2\cdot 3^{s+d+b+2}$. The rank is smallest when $d$ and $b$ are close to $\sqrt{s}$.

## Choosing the moment and the precision

[RefinedMoments.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/RefinedMoments.lean) estimates each weight separately using Cauchy–Schwarz. [Warmup.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Warmup.lean) starts at $2^{20}$. The first 13 rows reach order $20/8$ with accumulated exponent $344/8$. [PairedMoments.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/PairedMoments.lean) then advances two eighths at a time. At each step the smaller of two estimates applies to the remaining word. One comes from the lower moment and one from the induction on length. The spacing is bounded by the square root of the available length and the period of the key.

The 22 paired rows take the total to 35 rows. The seventh moment costs $2^{249}$ after rounding $1991/8$ up. Four more paired rows beyond order seven give order eight with constant $2^{321}$. The previous [57-row certificate](../../CollatzDeltaOne/PrimeTransfer/Prices/EarlyMoments.lean) gave $2^{262}$ and $2^{336}$.

[Truncation.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Truncation.lean) retains offsets at most $n^8 2^b$ in a slice of length $b$. The discarded set has at most $2^b/n^8$ elements. To estimate the retained sum of offsets, split off $k=\lfloor\sqrt n/2^{17}\rfloor$ final bits. The largest binomial atom controls their own offset, and an exponential tilt handles the tail where their weight exceeds $3k/5$. The retained sum is at most $4^b/2^{18}$. [SliceSplit.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/SliceSplit.lean) converts this to an energy factor of $1/340$ using
$$2^{-20}+2\cdot2^{-18}\le(1/340)^2.$$

[TightCount.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/TightCount.lean) counts active pairs by the injection $(h,i)\mapsto(i,h-i)$. For $w\ge100$ the count is at most $(2w+1)^2\le4.1w^2$. [RefinedEnergy.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/RefinedEnergy.lean) takes $w=n/344620000$ and allows a factor $2^{216}$ in the outer tail.

[NarrowCap.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/NarrowCap.lean) packs the same prefixes into smaller residue classes. For $p\ge40000$, $5i\le3p+15$ and $65b\le2p$ imply $149(i+b)\le94p$. Since $3^{94}\le2^{149}$, the modulus $3^{i+b}$ still fits below $2^p$.

[NarrowLoss.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/NarrowLoss.lean) separates the length of the barrier test from the length of the free suffix. Take $d=\lfloor t/34\rfloor$, $q=\lfloor d/100\rfloor$ and $p=t-d-q$. The new packing bound applies to $q+1+d$ digits. Failure of the barrier test costs at most $\mathrm{cap}(p)(99/100)^{q+1}$. The factor $100^5$ in the geometric estimate covers the shorter test. [NarrowStep.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/NarrowStep.lean) bounds the cost by $K(M+1)/(t+1)^4$, where $M$ is the prefix mass. The inequality
$$\frac{1}{(t+1)^4}\le\frac{1}{3t^3}-\frac{1}{3(t+1)^3}$$
leaves a total charge coefficient $K/(3(34D)^3)<0.09057281<0.091$ for $D=12270000000000000000$.

The average requires precision $3(34D)/5+3=2s+1$. Taking $s=3(34D)/10+1$ and using [the variable-radix construction](../../CollatzDeltaOne/FrozenReduction/Unconditional/Spine/Ramp.lean) gives rank $s+d+b+3$. At depth $d$ the available width is $(d+1)(d+4)/2$. The choice $d=15821125116$ and $b=23$ satisfies both $s+1\le(d+1)(d+4)/2$ and $2(d+1)\le3^b$. [NarrowBound.gain](../../CollatzDeltaOne/PrimeTransfer/Prices/NarrowDensity.lean) gives strict improvement over the previous variable-radix proof at stride 100. The decimal conversion uses $3^{91526}\le10^{43669}$ with multiplier $1367414723857933$. The proof uses no external interval count or assumptions about source prices.

The [higher-order construction](MomentLift.md) gives a separate **paper estimate** with $N=11468335896242808516$ in $10^{-10^N}$. Its finite checks do not certify the full proof in Lean.

## Short paths to 4

The previous [weighted average](../../CollatzDeltaOne/Positive/Windows/Weighted/Density.lean) uses one representative per unit class modulo $3^{60D+3}$ with $D=2^{78}$. The representative only has to reach 4. In the [mass comparison](../../CollatzDeltaOne/PrimeTransfer/Prices/OrbitMass.lean), an odd step in that path contributes a factor of three to the numerator, so the same lower estimate works for any such path.

For the [shorter representatives](../../CollatzDeltaOne/PrimeTransfer/Prices/Lifts.lean) fix $b>0$, $B=3^b$, $T=B^2$ and $M=3T^2$. Choose $k<4T$ so that
$$3x+1=8\cdot 2^k,\qquad x\equiv 1+(B-1)B\pmod{T}.$$
Powers of two through 4 cover the unit classes modulo $3T$, and one extra period leaves room for the odd step. Then $x(B+4)\equiv 3x+1\pmod T$. Write $4^T=1+3Tc$. Modulo $9T^2$ all powers of this expression are linear in the exponent. For every $m\ge0$ this gives
$$3z+1=8\cdot2^{k+6Tm},\qquad z\equiv x\cdot 2^{2T(B+4)m}\pmod M.$$
Indeed the two linear terms agree modulo $9T^2$ by the choice of $x$. Dividing the congruence by three leaves precision $M$.

Every unit $y$ is congruent to $x2^j$ for some $j<4T^2$. Divide $j=2T(B+4)m+r$. Then $z2^r$ represents $y$ and reaches 4 in $r+1+k+6Tm<54TB$ shortcut steps. Taking $b=15D+1$ covers all the required digits while charging only $2\cdot 3^{45D+6}$ steps. The decimal estimate follows by raising $3^{2251}\le10^{1074}$ to the power $6041943789722158247644$.

## The interval deduction

Let $D(N)$ count the [fast odd starts](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/D37Statement.lean#L16-L26) in $(N/3,N)$ with both of Banthia's deadlines. Even successes through $2n$ correspond to successes through $n$, hence
$$D(6n)\le A(6n)-A(3n)-A(2n)+A(n).$$
The right hand side divided by $2n$ tends to $\delta_1$. Banthia's bound $6n\le2^{38053} D(6n)$ for $n>0$ therefore gives $3/2^{38053}\le\delta_1$. Numerically the lower bound is $2.4137720451\cdot 10^{-11455}$, about 1212 bits below the target in Prices. The [external project](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/README.md) uses Lean 4.35.0-rc2 and the local package uses Lean 4.33.0. This repository checks the conversion separately from the external finite calculation.

## What remains to prove for the sharper estimate

[Prices.grid_threshold](../../CollatzDeltaOne/PrimeTransfer/Prices/Paper.lean#L18-L22) proves the numerical crossing without hypotheses. The density theorem requires two inputs for the same finite source set.

| Argument | What the proof uses | What remains |
|---|---|---|
| [Weights](../../CollatzDeltaOne/PrimeTransfer/Prices/Budget.lean) | The geometric majorant and numerical source budget, then all 34 simultaneous lines of the [envelope](../../CollatzDeltaOne/PrimeTransfer/Prices/Quotes.lean) | Construct the ridge measures and prove the mass, point and residue inequalities from the opening, sibling and shell estimates. |
| [Route](../../CollatzDeltaOne/PrimeTransfer/Prices/Route.lean) | The scaled opening comparison, the enlargement bound, [one batch per stage](../../CollatzDeltaOne/PrimeTransfer/Prices/Batch.lean), selection of four bids, and a finite last-stage cutoff | Supply the opening set and deficit, prove the lift and batch balance laws and construct the [last offers](../../CollatzDeltaOne/PrimeTransfer/Prices/Offers.lean), including a forecast for each receiver. |

[SourceProof.weights_iff](../../CollatzDeltaOne/PrimeTransfer/Prices/SourceProof.lean) removes the choice of the 34 sets of tickets. For each fixed band, group the maximal point weights by residue, cap the sum in each residue at its allowed maximum, and sum those capped amounts. The resulting total is attainable by decreasing all tickets in each residue by a common factor. Thus the 34 resulting scalar tests are necessary and sufficient on any proposed source set.

The [explicit set meeting all the weight requirements](../../CollatzDeltaOne/PrimeTransfer/Prices/SourceProof.lean#L264-L347) consists of the $2^{13471}$ points
$$y_n=2^{14233}+\frac{13\cdot2^{746}-1}{3}+6\cdot2^{746}n,\qquad 0\le n<2^{13471}.$$
These odd units have distinct residues modulo $3^{8972}$. The constant ticket $2^{-13481}$ works in every band. Their first odd return is $3\cdot2^{13487}+13+18n$ at step 746, below the ridge. This proves only the initial descent. Successful termination, all later odd iterates below the ridge, and the lift and visit constructions remain necessary on this set. A different set may be used if the ticket tests and the route are both established there. For sources defined using the accelerated map, [terminal_clocks](../../CollatzDeltaOne/PrimeTransfer/Prices/SourceProof.lean#L442-L454) derives the ordinary success and shortcut descent conditions from the accelerated orbit tests.

[Prices.narrow_bounds](../../CollatzDeltaOne/PrimeTransfer/Prices/Bounds.lean) gives the unconditional lower bound and both conditional transfers for the same limit. The earlier theorems `Prices.bounds` and `Prices.refined_bounds` remain available as corollaries. [Combined Leaner check](https://github.com/randogelist/test/actions/runs/53103715146/job/164442210752).

The offers use the actual [five-stage price](../../CollatzDeltaOne/PrimeTransfer/Prices/Invoice.lean) at the first successful level. A Lean bid $j$ denotes level $j+1$ in the derivation. A source with no success through level $n$ gets index $n$ and zero weight. The proof uses the ridge test to separate sources, the fixed suffix to recover each prefix endpoint, and [one more shortcut step](../../CollatzDeltaOne/PrimeTransfer/Prices/Separation.lean) to account for an ordinary iterate skipped by the shortcut map.

The [comparison ledger](../../CollatzDeltaOne/PrimeTransfer/Prices/Ledger.lean) checks the rounding at all 221 dates from 25 through 245. The [delayed comparison](../../CollatzDeltaOne/PrimeTransfer/Prices/Projection.lean) gives $0.13196807048$ from those prices and the mass and renewal estimates. The [forecast hypothesis](../../CollatzDeltaOne/PrimeTransfer/Prices/Certified.lean) still requires the analytic estimates for the actual mass and the eventual supply of distinct affine visits. [Visits](../../CollatzDeltaOne/PrimeTransfer/Prices/Visits.lean) and [Starts](../../CollatzDeltaOne/PrimeTransfer/Prices/Starts.lean) turn that supply into a single odd-start harmonic bound.

[Leaner verified the complete target](https://github.com/randogelist/test/actions/runs/53089622197/job/164397982211) at [46cc1d6](https://github.com/randogelist/attack-on-stokes/commit/46cc1d62e6b4b800236722082735929fc2984a64) via the [pinned request](https://github.com/randogelist/test/blob/b3ee8464a4e6413596b53292485fc399f50424b2/requests/collatz-prices-r31-e01-46cc1d62e6b4.json). Both `grid_threshold` and `paper_density` report only `propext`, `Classical.choice` and `Quot.sound`. The `Certificate` module built in 9.2 seconds in this run.

The new calculation combines 34 simultaneous sets of weights on the same sources. At each rejection level take the best lower bound they give on actual reciprocal mass. This is legitimate even if the maximizing table changes at every level. The resulting bound is more than 14 times $1.711366453\cdot2^{-36844}$ from the single-table calculation with the same header.

## The smaller grid certificate

The opening test needs $F_0(1073925)\ge858501148000000000000000$. The last digits of the true entry are unnecessary. From column 1, use [139 consecutive blocks](../../CollatzDeltaOne/PrimeTransfer/Prices/Certificate.lean) covering the remaining 1,073,924 transitions. Each block gives five pairs of cubics $v_i(t),f_i(t)$ in the local integer coordinate $t$.

Write $u_i/l_i$ for the five rational coefficients in [Grid](../../CollatzDeltaOne/PrimeTransfer/Prices/Grid.lean). For a block of length $h$ the checks for $0\le t<h$ are

$$
\begin{aligned}
262145\,v_i(t+1)&\le262144\,v_i(t)+y_i(t),\\
l_i(f_i(t)+1)^2&\le u_i v_i(t) \quad\text{when }f_i(t)>0.
\end{aligned}
$$

Here $y_i=f_{i+1}$ for $i<4$ and $y_4=6224790086443310388891794$. The zero bid needs no square test. The next block starts at or below the preceding block's $v_i(h)$. Thus monotonicity of the integer updates gives a lower bound at every date. There are 695 row checks across the blocks.

For a polynomial $P(t)=\sum a_jt^j$ of degree at most $m$, the [interval test](../../CollatzDeltaOne/PrimeTransfer/Prices/Cubic.lean) expands $z^mP(t)$ in $t^s(z-t)^{m-s}$. Each coefficient is

$$
\sum_{j=0}^s a_jz^j\binom{m-j}{s-j}.
$$

Nonnegative coefficients suffice on $[0,z]$. When $z=0$, check the constant term. Use degree 3 for the updates and degree 6 for the squares. [The induction](../../CollatzDeltaOne/PrimeTransfer/Prices/Block.lean) passes only five lower bounds and the position between blocks.

[The fitting algorithm](fit.py) solves the cubic difference equation with a nonnegative correction for the starting value. It interpolates four rounded roots and lowers the constant term to cover the worst square residual. Lean checks the resulting inequalities independently of how the coefficients were found.

The independent integer replay gives the lower bound $858501164130565213010818$, above the opening target. Direct evaluation gives $858501337661419686520291$. The block test does not require the exact result or minimality of the crossing date.

## What to replay

From a checkout, run `python -B replay.py` here to exercise the chain on all units for four small moduli, test the variable-radix construction on all units at two small depths and at selected boundaries at depth two, check the moment tables and final constants, unpack the 221 ledger entries, reproduce the sharpened rational conversion, and check the cubics. Add `--full` to evaluate the grid one column at a time. Run `python -B fit.py` to regenerate the 5,560 signed coefficients from the 139 lengths and compare them with the stored witnesses. Run `python -B check.py` with Python 3.10 or later. No downloads or extra packages are needed. [shells.py](shells.py) checks the 34 tables by rational arithmetic. [check.py](check.py) checks the updated source budget, slope integral, grid, crossing, price, conversion, and threshold. Floats and decimals only display results.

The argument builds on Rahil Banthia's [local interval proof](https://github.com/anotb/collatz-density-local/tree/4054f88bfe7775b873b2da95805eb8a397bfb1f9), [paired decoder](https://github.com/anotb/collatz-density-pairs/tree/324fc1d7c4b9c81da40908e73bdc0077183e664f), [source bounds](https://github.com/anotb/collatz-density-sources/tree/719847ffd93bd207f18332e17a23322ec017222e) and [foundation](https://github.com/anotb/collatz-density-foundation/tree/b14a241be34ab9e6a268d5033f3924760f447c22). The January 1 working papers supply the following inputs. The arithmetic checks above use their numerical consequences.

| Working paper input | Numerical or analytic requirement |
|---|---|
| Delta1, Current, Header and First | Coverage of all units modulo $3^{87}$ with 50 marks in $154+222+418+525+1089=2408$ positions. Successive omissions for widths 525, 418 and 222 are 19773, 24869 and 0. |
| Reinstantiation, Fourth Edition, Slice | Time 15008 and deficit 1587289 at precision 2091. The exceptional fraction is at most $2^{-1587289/65536}$. The suffix has 17416 positions and 531 marks. Use [route outside](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/D37OpenCore.lean#L60-L108) directly. |
| Reinstantiation, Fourth Edition, Branch and Decoder | Five net credits and five joint ratios listed in the checker, with the original stage balance and clock loss. |
| Reinstantiation, Fourth Edition, Supply and Source | Ridge opening and crossing, sibling exclusion, profile transfer, and seven parity shell maxima. We change the early charge and the weights below. |
| Frontier, Prices, Density and Visit4 | Disjoint receiver assembly and the full-horizon visit lower bound $0.13196807048$ normalized by $3\cdot2^{65}$. Use twice this constant in density conversion. |

## Source budget

For the successful [Ridge sources](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37RidgeVisit.lean#L22-L77) write $A=2^{14233}$, $M=3^{8972}$ and $v(y)=2^{753}(y/A)^{.055}/y$. With $\kappa=.002287$, use the layer price $2^{-\kappa a_j}$ of Supply with $a_j=1.48d-88$, $d=j+1$. The averaged late factor becomes $2^{88\kappa}<1.149699$. At each cut, pay the excess over this price for incident sites at earlier dates using the [fixed-date bound](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37RidgeSmall.lean#L46-L72).

Here is the revised excess calculation. Write $b=.437705-\kappa$ and $t_j=1.58496(21+d)$. At date $0\le m<a_j$ set $a_j-m=h+\theta$ with $h$ an integer and $0\le\theta<1$. The bound for this date is

$$
2^{29-.40966t_j+.437705+b a_j}
(1-2^{-\kappa(h+\theta)})2^{-b(h+\theta)}.
$$

The leading exponent is below $-22.514-.00487d$. The remaining product is at most

$$
.001586\cdot .74^h\frac{h+\theta}{1+.30\theta}
\le .001586\cdot .74^h\max\{h,(h+1)/1.30\},
$$

by $1-e^{-x}\le x$ and $e^x\ge1+x$ with $.693<\log 2<.693147181$. Only $h=0,1,2,3$ require the second endpoint. Sum over $h$ once per layer. Start the geometric sum at $d=60$ since $a_j<0$ earlier. The resulting debit and the other unchanged invoice terms in `budget()` give $T=.00057507103$.

For each of 34 caps, the integer weights in shell $j=0,\ldots,6$ and residue $r_i\bmod243$, $r_0=0$, $r_{i+1}=4r_i+1$, are read in units of $10^{-10}$. Multiply them by $v(y)$ in that shell and use zero beyond. The profile starts with the nine direct bounds, then takes three upper transfer steps as in Supply. The sibling check pays the larger of the direct sum through shell 20 and the leaf charge. It also checks each point cap and each row's dot product with the seven shell maxima. Thus each table gives its own nonnegative weights $t_y$ on the same sources with

$$
\sum t_y\ge T,\quad t_y\le C\,2^{753}/y,\quad
\sum_{y\equiv u\bmod M} t_y\le D\,2^{753}/M .
$$

The dual calculation in [shells.py](shells.py) puts the largest rejection scale within $3\cdot10^{-9}$ of the optimum **for these profile demands and shell maxima**. This only bounds the rightmost endpoint. We do not assert global optimality of the resulting density.

## Using all the tables at once

At the last stage write $p_j=2^{762}\phi(B_j)$ for the scaled exceptional fraction at bid $j\ge1$. Here $\phi(B)=3|B|/(2M)$. The $B_j$ are nested decreasing. Let $j_y$ be the first bid that covers source $y$, possibly infinite. Total **unweighted reciprocal mass**, in units scaled by $2^{753}$, obeys

$$
A_j=\sum_{j_y\le j}2^{753}/y\ \ge\
L(p_j),\qquad L(p)=\max\left(0,\max_{C,D}\frac{T-Dp/768}{C}\right).
$$

Indeed the rejected weight is at most $(2D/3)\,2^{753-762}p_j=Dp_j/768$, and each accepted weight respects its point cap. The sum on the left is independent of the table.

Write $X=\max 768T/D$ and $\beta=-L'$ on the finitely many linear intervals of $[0,X]$. Then $L(p)=\int_0^X\beta(z)\mathbf1_{p<z}\,dz$. Use $r=1+1/262144$, $q=r^{33}$, and $w_j=(r-1)r^{-j}$. Define $j(z)$ to be the first $j$ with $p_j<z$, with the same infinity convention. Put $\ell(z)=1-r^{1-j(z)}$. The two relevant sums are

$$
\int_0^X\ell(z)\,dz=\sum_{j\ge1}w_j\min(X,p_j)
\le \sum_{j\ge1}w_jp_j ,
$$

$$
\sum_y (2^{753}/y)q^{-j_y}
=\sum_{j\ge1}(q^{-j}-q^{-j-1})A_j
\ge\int_0^X\beta(z)q^{-j(z)}\,dz .
$$

Both identities follow by summing geometric series. The decreasing sets lie in a finite residue space, so there are only finitely many distinct cut points.

With $k$ steps remaining the grid below gives $\sum w_jp_j<X(1-r^{1-k})$. Therefore $u(z)=r^{k-1}(1-\ell(z))$ integrates to at least $X$. Choose piecewise constants $v\ge\beta^{-1/32}$ and put $H=\int v$. Hölder, or the tangent inequality in [Layers.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Layers.lean), gives

$$
q^k\sum_y (2^{753}/y)q^{-j_y}
\ge \int_0^X\beta u^{33}
\ge X(X/H)^{32}=Y>0.0002824420837 .
$$

For Lean take the common subdivision by all changes in $j(z)$ and $\beta(z)$. Use the subinterval lengths as weights and $s=X/H$. This uses the same $j_y$ for every table and counts each selected source just once.

## Five-stage calculation

At stage $i$, use the records in [check.py](check.py). Set $a=(24,48,96,192,384,762)$, $h_i=2^{2a_i-a_{i+1}}(1-J_i/49999999)/.525333$ and

$$
P_i=2^{35+B_i}\frac{2.850287(1.130935)^{32}}{.02449}
\left(\frac{49153\cdot3^{m_i}}{2\,\mathrm{rad}_i}\right)^{.583}R_i^{33}.
$$

The Branch and Prices input is that a miss at factor $P_iq^j$ pays at least $G_i(1-r^{-j})$. Taking each residue at its greatest failed index up to a finite cutoff and applying the [stage balance](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/D37DeltaIceMeltMass.lean#L80-L148) gives
$\sum_{j\ge1} w_j\,2^{a_{i+1}}\phi(B_j)\le f_i(k)^2/(h_iG_i)$
when the current scaled fraction and enlargement are at most $f_i(k)$. Pass to the increasing limit in the cutoff.

The integer grid uses $S=10^{24}$, $N=262144$ and $f_i=F_i/S$. At the terminal row put $V_4(0)=V_4(1)=0$ and use
$V_4(k)=\lfloor(NV_4(k-1)+\lfloor SX\rfloor)/(N+1)\rfloor$
for $k\ge2$. This rounds down $SX(1-r^{1-k})$. On earlier rows put $V_i(0)=0$ and use
$V_i(k)=\lfloor(NV_i(k-1)+F_{i+1}(k-1))/(N+1)\rfloor$.
After each row set $F_i(k)=\max(0,\lfloor\sqrt{S h_iG_i V_i(k)}\rfloor-1)$.
A positive entry gives strict slack. For $i<4$ the rounded convolution forces some bid $j\le k$ with scaled fraction strictly below the next allowance at $k-j$. Every positive entry covers the enlargement because $2^{24+a_i}S\le3^{m_i}$.

For these inputs the checker compares all 299 opening times from 14850 through 15148. It bounds fractional powers of two by nested integer square roots rounded both ways. For each time it finds the first crossing or a lower bound on its index if no crossing occurs by step 2000000. Rounding each multiplication by $r$ in both directions proves that $2^t q^{K(t)}$ is smallest at $t=15008$ on this grid.

The first row crosses $S\cdot2^{24-1587289/65536}$ at $K=1073925$, between the integers 858501135356640743170098 and 858501337661419686520291. All prices together satisfy $P=q^K\prod_i P_i<1.166209781\cdot2^{19432}$.

For the last bid of each successful source, append one suffix to each prefix. By the paper disjointness argument the receivers are distinct and no orbit meets two. The prefix families and nonnegative offsets give

$$
Z=\sum_{t\in\mathcal T}\frac1t
\ge \frac{3^{531}}{2^{753+17416}P}
\left(q^k\sum_y (2^{753}/y)q^{-j_y}\right)
>1.5194015\cdot 2^{-36772}.
$$

## The harmonic window

The number of odd successes through $2n$ is $A(2n)-A(n)$ since the even successes are doubles. In [Harmonic.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Harmonic.lean) let $L=10^{15}(t+1)$ and $R=(2\cdot10^{15}+1)(t+1)$. The sum covers odd successes in $(2L+2,2R+2]$ with each reciprocal rounded up by replacing its odd denominator by the preceding even integer. For $N=\lfloor9R/4\rfloor$ this contains the paper visit interval $[\frac49(1-2^{-57})N,\frac89N)$ for all sufficiently large $t$. Thus the full-horizon visit and disjointness estimates give the eventual lower bound $0.13196807048\,Z/(3\cdot2^{65})$ on the window. Lean proves that any such eventual lower bound is at most $\delta_1\cdot0.693147181/2$. Substitution gives $\delta_1>a$ on the paper inputs.

[Leaner replay of the conditional endpoint](https://github.com/randogelist/test/actions/runs/53082930761/job/164376773799) at [ba4b38c](https://github.com/randogelist/attack-on-stokes/commit/ba4b38c64445d64b32e7425ed5808efc566aa002).

With $e_j=(89/(2\cdot10^{16}))^{j+1}$, the checker verifies $e_{772}<a<e_{771}$. If $b=1-\delta_1$ and $J=b\delta_1$, then $J-e(1-e)=(b-e)(\delta_1-e)$. Hence an upper estimate $J\le e_{772}(1-e_{772})$ would imply $b\le e_{772}$. The upper estimate is still required.
