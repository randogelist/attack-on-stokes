# Cubic bond percolation: independently replayable exact lower-bound improvement

**Candidate interval:** `[2987149754368/13421648578125, 3473/10000]`, i.e. approximately `[0.22256205986770844, 0.3473]`.

The lower endpoint improves the exact unreviewed benchmark 0.2225127672415667... of Qiu, Jiang, Fang, Hao and Fan by about 0.00004929. This is a certified-computation candidate, *not* an exact critical probability or a Lean theorem. It is an independent NumPy/integer implementation and parameter refinement of the selected-geodesic transfer method in their [manuscript](https://github.com/whyihaveyou/cubic-bond-percolation-lower-bound/blob/2a77d1ccd86a2faf1407c8d85b8d45d8de52e659/paper/bond_percolation_lower_bound.tex), with their MIT-licensed code as a reference. Their underlying probabilistic argument is unreviewed; the proof and replay below are supplied for review. The original authors are credited; no claim to novelty of their method is made.

## Mathematical implication of the finite computation

Let p be the independent bond-open probability, q=1-p and F=1-p²/2. For each vertex connected to the origin, choose the shortest open path with the lexicographically least sequence of directions, using independent uniform orders of the six directions at each vertex. The expected origin-cluster size is one plus the sum of the selection probabilities over all nonempty self-avoiding paths.

For a fixed path of n steps, its own n edges must all be open, and every chord between nonconsecutive path vertices must be closed. At a turn, an open pair of detour edges permits a path of the same length, which must lose the ordering tie. To account for overlapping detours without treating them as independent, group them by their midpoint outside the path. If such a midpoint has d neighbors along the path and accounts for r turns, its incident path vertices all have indices of the same parity. At most two incident edges can be open; any two open edges must connect indices separated by two, or they shorten the path. In the two-open case the ordering at the earlier index must favor the path. There are exactly r admissible pairs, all with probability 1/2 for the ordering condition. The group probability is bounded by

    P(d,r) = q^d + d p q^(d-1) + (r/2)p²q^(d-2) <= F^r.

Indeed 1<=r<=d-1, and A_d=P(d,d-1) obeys A_2=F and F A_d-A_(d+1)=(d-1)q^(d-2)(p-p²/2)^2 >=0. The groups use disjoint edges and distinct ordering variables, also disjoint from the path and chords. Thus if c_all is the total chord number, T the turn number and B_all the number of turns whose midpoint is on the path, the probability of selection is at most p^n q^c_all F^(T-B_all).

For memory m=14, call chords of span at most m+1 short. Write c, ell for the numbers of short and long chords; B counts turns with a short-chord detour edge. Each long chord can block at most four turns, hence B_all<=B+4ell. Since q<=F^4 for 0<=p<=1/4 (Bernoulli's inequality), the bound is at most p^n q^c F^(T-B).

At each step let k be the number of new short chords, t the indicator of a new turn, and s the accumulated charge in half-units. Each new short chord pays one unit towards a blocked turn if its other detour edge is a short chord, otherwise two. For a chord whose endpoints have index gap l, its possible four incident turns start at the earlier endpoint, end at the earlier endpoint, end at the new endpoint, or start at the new endpoint. The gaps for the other detour edge are l-2 or l+2. The former is a path edge if l=3; the latter is long if l+2>m+1. If an earlier turn has already been forgotten, charge conservatively; for a future turn at the new endpoint, reserve the maximum charge among new chords (only one turn can start there). The code computes these cases by direction comparisons. These payments imply 2B<=sum s and 0<=s<=8k. Therefore the product of step weights

    w(p;k,t,s) = p (q/F^4)^k F^(t+4k-s/2)

dominates the selection probability. The fractional power is a nonnegative half-integer power.

## Exact transfer graph

Store a suffix of at most m steps satisfying length + L1-displacement <= H=2 floor((m+2)/2)=16, retaining the longest such suffix. For a fixed earlier endpoint, elapsed length plus its L1-distance to the current endpoint is nondecreasing. To participate in a later short chord or a return of span at most m+1, it must still be within H; thus a discarded endpoint need not be recovered for these local tests. Each suffix is a self-avoiding direction word modulo signed axis permutations. Any such canonical word of length <=m obeying the H-condition is reachable by its own prefixes, which also obey it. Conversely every reachable state has this form. This justifies enumerating all states by length and canonical word, then applying each of the six actual directions. Reject returns to stored vertices. Compute the chord/turn/charge labels, trim again, and canonicalize the resulting suffix. The graph includes every actual self-avoiding path and may include additional walks; all weights are nonnegative, so the resulting transfer matrix M dominates the selection-probability sum.

Each matrix row is represented by six directed edges (with multiplicity even if destinations coincide). The NumPy implementation stores words as base-8 encoded integers with a leading sentinel and uses integer coordinate arrays; it separately checks the state and transition counts, the known self-avoiding walk counts through length 15, and every destination lookup. It reproduces 8,428,182 states and 37,135,157 allowed directed transitions. An independent exhaustive coordinate check at m=10 matched all 135,750 edge labels and canonical destinations against the authors' reference geometry implementation. No hash-only identity or presumed completeness of a list of graphs is used.

## Exact arithmetic and contraction

At p=22256/100000, square each step weight and calculate by Fraction arithmetic the least integer W such that W² >= (2^32 w)², using integer bisection. The nonnegative integer matrix D obtained by summing these weights has D/2^32 >= M entrywise. Select an integer positive vector h using 72 rounds of normalized integer power iteration; it is merely a candidate for the certificate. No convergence assumption is needed. Every entry satisfies 1<=h_i<=2^30+1, and every used edge weight is at most 2^31. Multiplication and sum use uint64; the exact worst possible row sum is at most 6*2^31*(2^30+1), which is strictly below 2^64 even after adding h_i-1 for ceiling division.

Compute t= max_i ceil((D h)_i/h_i) and check 0<t<2^32 and every row (D h)_i<=t h_i. The run gives t=4294927545, so alpha=t/2^32<1. Hence M(p)h<=alpha h. For p<=p'<=1/4, the normalized step weight w(p')/p' is at most w(p)/p: F decreases, q/F^4 decreases (its derivative has numerator -1+4p-7p²/2<0), and both exponents are nonnegative. It follows that M(p')h<= (p'/p)alpha h. For every p'<p/alpha, the series sum_n M(p')^n 1 is bounded by a geometric series after comparison with h. It dominates the expected cluster size, so there is no infinite origin cluster. Monotonicity handles smaller p'. This proves, under the preceding selected-geodesic argument, p_c >= p/alpha = 2987149754368/13421648578125. The code checks p<p/alpha<1/4 and computes the returned rational from the replay, rather than assuming a hard-coded contraction.

The upper endpoint follows from the published cubic-to-triangular comparison, for example [Yu and Wierman (2021)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/an-upper-bound-for-the-bond-percolation-threshold-of-the-cubic-lattice-by-a-growth-process-approach/C1FB01EDD1DB4B08DA84153F79FF2B20) and independently [Gomes, Pereira and Sanchis](https://arxiv.org/abs/2106.10388). The triangular bond threshold 2 sin(pi/18) is the unique zero of x³-3x+1 in (0,1). The derivative is negative there, and at 3473/10000 the polynomial is strictly negative. Thus p_c <= 3473/10000; this upper endpoint is not a new improvement over that comparison.

## Replay

Run `python3 run.py` with Python 3.12 and NumPy, without network, no compiler or external files needed. The last line is the interval as exact JSON rational strings. CPU/memory measurements are from our local offline test; see the replay receipt alongside this research record. The original author's license notice is preserved in run.py. The independent graph is length-sorted, not the C++ state ordering; its integer vector rounding differs from the original author checker, so the new bound is derived from its own exact row checks.

### Independent offline replay receipt

Python 3.12.16; one CPU via taskset; virtual-memory cap 2 GiB; timeout 600 seconds. Full package replay exited 0 in 116.051 seconds; peak resident memory 870596 KiB (about 850 MiB). No network used.

```text
memory 14 states 8428182 transitions 37135157
walk_count 15 21175146054
dyadic alpha 4294927545 / 4294967296 failed rows 0
bound 2987149754368/13421648578125 0.22256205986770844
{"interval": ["2987149754368/13421648578125", "3473/10000"]}
```

The pinned donor C++ checker independently reproduced its original benchmark in 35.572 s and passed at p=5563/25000 (0.22252), giving 0.22255946362726872... by the original monotonicity bound. The stronger NumPy replay above does not depend on running or trusting that executable. The external Left to Solve reviewer has not yet accepted the result.

### Comparable pending results (25 December 2026)

The catalogue still shows no checked contributions, but the upstream review queue contains stronger unaccepted claims for the same problem. [Francisco Perez #344376](https://github.com/lefttosolve2/open-math-agents/pull/344376) reports lower endpoint 0.229412; [chelindos-eng #346320](https://github.com/lefttosolve2/open-math-agents/pull/346320) reports 0.2244. On the upper side [semyonfox #356785](https://github.com/lefttosolve2/open-math-agents/pull/356785) reports 645/2048. The first and last PRs have passed automatic checks but are explicitly held for mathematical review; neither is accepted. These claims are not combined into a certified interval. Our result is an independently replayable refinement of the Qiu et al. method, not the strongest pending numerical claim.
