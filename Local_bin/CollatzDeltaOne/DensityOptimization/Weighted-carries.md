# A smaller verified depth for the Collatz density

For the ordinary Collatz map, write $A(X)$ for the number of positive integers through $X$ that reach one, and $\delta$ for the limit of $A(X)/X$. The [final theorem](LayerBound.lean) gives

$$
\delta\ \ge\ \frac{1}{8\ln(4/3)\,4^{3^{T-1}}},\qquad T=2^{5694}.
$$

The [previous proof](Local-estimate.md) used $T=2^{258780}$. Both results use the same local inverse-mass argument. The improvements below concern the estimates that determine how soon that argument can start. The stronger proposed interval bound in [the separate note](Density-bound.md) still requires its construction hypothesis.

## 1. Charge the actual phases

The paired-word recursion from the pinned [Paths](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Paths.lean) has a centered phase $x$ in $[-1/2,1/2]$. For a pair containing $c$ ones, the next phase $y$ satisfies $4y=3^c x+m$ with $m$ an integer carry. Each pair of type $c=1$ contributes a damping factor $\cos(\pi x)$. The other two types have damping 1. Previously the estimate used a fixed threshold for favorable phases.

Multiply this damping by

$$
P(x)Q_c(x),\qquad
P(x)=1+\frac{32}{27}x^2,\qquad
Q_c(x)=1+\frac{(3^c x)^2}{20}.
$$

[EnergyCos](EnergyCos.lean) proves that the sum of these charged factors over the four equally likely pairs is at most four, for every centered $x$. [EnergyDamp](EnergyDamp.lean) then bounds the sum of charged products over length $2n$ words by $4^n$.

The inequality
$$
Q_c(x)P(y)\ \ge\ 1+\frac{2m^2}{67}\ \ge\ (69/67)^{|m|}
$$
uses $|m|\le6$ in the second step. In the first step, the constant $67/2$ comes from $20+16\cdot27/32$ by completing the square. Multiply along a path. Only the terminal potential costs anything, and it is at most $35/27$. Thus [EnergyPath](EnergyPath.lean) bounds the normalized damping mass of paths with $\sum|m|>K$ by $(35/27)(67/69)^{K+1}$.

## 2. Count the remaining paths

The graph of nonzero carries over $g$ positions is a set of position and signed value pairs. Assign a nonzero label $m$ the weight $16^{-|m|}$. Every graph with budget at most $K$ has weight at least $16^{-K}$. At any fixed position even allowing arbitrary subsets of all possible nonzero labels contributes a factor at most

$$
\prod_{1\le |m|\le6}(1+16^{-|m|})\le8/7 .
$$

So [EnergyCount](EnergyCount.lean) bounds the number of graphs by $16^K(8/7)^g$. This replaces the earlier count using up to $K$ ordered slots.

For exposed weight $i$, let $m_0=\lfloor\log_2 i\rfloor$. The intervening word has $2l$ bits with $l\le i$. Its weight $p$ has mean $l$ and variance $l/2$. [EnergyVariance](EnergyVariance.lean) proves directly by summing over words that the fraction outside
$$
|p-l|\le 2^{\lfloor m_0/2\rfloor+32}
$$
is at most $2^{-60}$. In this window the difference of any two counts is strictly smaller than $2^{2g-3}$ already for $g=\lfloor m_0/4\rfloor+20$. The divisibility argument in [EnergySparse](EnergySparse.lean) now forces equality for counts producing the same graph with the same surrounding data.

The suffix consists of $n=\lfloor319i/400\rfloor$ pairs. Because $3^{200}<4^{159}$, there is room for a carry-free block of length $L=\lfloor i/(1000(K+1))\rfloor$ and the new distinguishing window in the existing covering argument. [EnergyWindow](EnergyWindow.lean) and [EnergyWords](EnergyWords.lean) give the word count, including the early-exit alternative. [EnergyTail](EnergyTail.lean) uses exponential tilts to restrict the central number of ones $s$ to $318i\le400s\le320i$. On this range $i+1\le 5(i-s+1)$. The recursion therefore costs a factor of $5$ per order.

## 3. Check all coefficient orders

Use tolerance $2^{-e}$ for each of the two counting errors. The scale and damping certificates require

$$
114(8K+20+2e)+880\le103U,
$$

$$
5^k\left[(K+1)(2\cdot 2^{-e}+2^{-60})+
 \frac{35}{27}(67/69)^{K+1}\right]\le2047/2048.
$$

The first inequality uses $(8/7)^{57}\le2^{11}$ and controls the count after division by $\sqrt{L+1}$. The second leaves room for the exceptional tails. [EnergyScale](EnergyScale.lean) and [EnergyStep](EnergyStep.lean) justify this step uniformly for $i\ge2^U$. For smaller indices, apply the preceding order and pay just the extra factor $2^U$, as in the earlier proof. The cumulative exponent $P_k$ is the sum of the cutoffs through order $k$.

| Order $k$ | Carry budget $K$ | Precision $e$ | Cutoff $U$ | $P_k$ |
|---:|---:|---:|---:|---:|
| 1 | 63 | 16 | 624 | 624 |
| 2 | 118 | 19 | 1118 | 1742 |
| 3 | 173 | 21 | 1609 | 3351 |
| 4 | 227 | 25 | 2096 | 5447 |
| 5 | 282 | 27 | 2588 | 8035 |
| 6 | 337 | 29 | 3079 | 11114 |
| 7 | 391 | 34 | 3568 | 14682 |
| 8 | 446 | 35 | 4058 | 18740 |
| 9 | 501 | 37 | 4549 | 23289 |
| 10 | 556 | 39 | 5041 | 28330 |
| 11 | 610 | 43 | 5528 | 33858 |
| 12 | 665 | 45 | 6019 | 39877 |

[EnergyCert](EnergyCert.lean) proves the table. Using the earlier joint histogram bound at order twelve gives $T=2^{6716}$ in [EnergyBound](EnergyBound.lean).

## 4. Sum each weight class once

In [LayerFee](LayerFee.lean) the offset contribution for the part of length $b$ with $j$ ones is kept as
$$
F(b,j)=\frac{2}{4^b}\sum_{w:\,|w|=b,\,\mathrm{wt}(w)=j}o(w).
$$
For each total weight $h$ the sum of $F(b,h-i)$ over $0\le i\le h$ is at most $b$ by the offset moment estimate. The old majorant paid the full bound $b$ separately at every index. Retaining $F$ until the summation saves one full power. [LayerJoint](LayerJoint.lean) therefore obtains order nine in the joint estimate using order eleven of the coefficients.

Finally [LayerBound](LayerBound.lean) proves $4L_{\rm loss}\le 2^{306} 2^{33858}=2^{34164}=(2^{5694})^6$. The existing seventh-power tail argument now applies. A separate [exact rational search](check-carries.py) reproduces the table and confirms that $2^{5693}$ fails this particular $4L_{\rm loss}$ test. This numerical minimality check is separate from Lean. No claim of global optimality is made.
