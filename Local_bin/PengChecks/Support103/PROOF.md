# Peng’s factor two for 103 positive terms

**Claim.** Suppose $x$ is a nonnegative real sequence on the positive integers with support $S$ of size at most $103$. There is no restriction on its largest index. Then
$$
  \sum_{a,b\ge1}(a+b)(a^2+ab+b^2)x_ax_bx_{a+b}
  \le 2\left(\sum_{a\ge1}x_a\right)\left(\sum_{b\ge1}b^3x_b^2\right).
$$
This is a restricted result on [Peng’s Problem 3.4](https://arxiv.org/pdf/2606.27606#page=7). The unrestricted inequality remains open. The proof uses the accompanying Python integer certificate. The [Lean reduction](../../../Peng/Lean/Support.lean) assumes `Plans103`. Constructing those witnesses in Lean remains open.

## Provenance and new ingredients

The starting point is [PythonProgrammer77’s 80-support argument](https://gist.github.com/PythonProgrammer77/ce25906ec4cff629bb8bbb8bcaf2f081), [Left To Solve](https://lefttosolve.com/p/arxiv-2606.27606) notes 3276206 and 3276214, building on rongou and Cameron-Lyons (3004032, 3004038, 2951685). We retain the chain allocation and the method of pricing lengths.

Here we reserve part of the budget on **every ordered pair of comparable indices in one direction**. An inequality on ordered lists lets us use this reserve for an entire group of consecutive sites at once. We also sharpen the rank bound by counting separately the edges incident to a specified progression. These changes allow larger supports.

Run **python verify.py** with Python 3.9 or later and assertions enabled. It requires only the standard library. The checker uses arbitrary-precision integers. All decimal constants in this argument are exact.

## 1. Reserving mass on directed pairs

Write $z_b=b x_b$, $v_b=b^{3/2} x_b$, and $A E_3=\sum_{a,b}x_a v_b^2$. For each $a\in S$, partition $S$ into its maximal progressions of step $a$ (called runs here). Let $L$ be the length of a run, and number its positions $j=0,\ldots,L-1$.

The table G in verify.py specifies $g_L=G[L-26]/10^4$ for $26\le L\le 103$. Set $g_L=0$ for smaller lengths. Split a run into its first $\min(L,52)$ sites and the remainder. Assign the first group the charge $g_L$ and the second group the charge $g_L\,\mathrm{rate}(L)/100$ as defined in the checker. A site at $b$ is charged only if
$$
 r=b/a>t_L=\max(14,(\min(L,52)-1)/3).
$$
Write $w_{ab}$ for its group charge if charged, and zero otherwise. For any one group the charged indices satisfy $d\le4b$ whenever $b<d$ are both charged. Indeed, their distance is at most $(\min(L,52)-1)a$, as the second group has at most 51 sites.

Give each site the capacity
$$
 c_{ab}=
 \begin{cases}
 0.89 & b=a,\\
 2-a/(5b) & b<a\le4b,\\
 2+w_{ab}/r & \text{otherwise}.
 \end{cases}
$$
We first establish the run estimate $C\le\sum_{a,b\in S} c_{ab}x_a v_b^2$. This gives
$$
 C\le2 A E_3-1.11\sum_{b\in S}z_b^3
 -\tfrac15\sum_{\substack{b,d\in S\\ b<d\le4b}} z_b^2z_d
 +\sum_{a,b\in S} w_{ab}z_a z_b^2. \tag{1}
$$

### Run estimate and its integer verification

Choose $0\le h_{ab}\le c_{ab}$ and set
$$
 k_{ab}=\sqrt{h_{ab}(c_{a,a+b}-h_{a,a+b})}
$$
when $a,b,a+b\in S$. By $2uv\le u^2+v^2$, each edge uses the outgoing allocation $h_{ab}$ at the source and the remaining allocation $c_{a,a+b}-h_{a,a+b}$ at its target. Therefore
$$
 \sum_{\text{ordered edges}}2 k_{ab} x_a v_b v_{a+b}
 \le \sum_{a,b\in S} c_{ab}x_a v_b^2.
$$
To compare with $C$, pair the two orders and use $x_bv_a=r^{-3/2}x_a v_b$. For edges with $r\ge1$, it suffices to have
$$
 k_{ab}+r^{-3/2}k_{ba}\ge T(r),\qquad
 T(r)=\frac{r^2+r+1}{\sqrt{r^3(r+1)}}.
 \tag{2}
$$
The same condition works at $r=1$ by taking half the paired inequality.

Set $h=c$ when $r\le1$, and $h=0$ at the end of a run for $r>1$. For $1<r\le2$ with a predecessor enforce $h\le H_i/U$ on cell $i$, where $U=10^9$, $D=300$ and
$$
 H_i=\left\lfloor U(0.31+0.62s-0.20s^2)\right\rfloor,\quad
 s=(i+1)/D,\quad 0\le i<D.
$$
Here cell $i$ is $(1+i/D,1+(i+1)/D]$. The sequence $H_i$ increases. At $r=1$ the forward edge has squared weight at least $0.89(2-0.73)\ge 9/8$, as required.

For $r>1$ the reverse edge in (2) starts at ratio $1/r$ with $h=c$ and ends at $1+1/r$ with a predecessor. The end has capacity 2. Thus it suffices to allocate the forward weight left after subtracting the guaranteed reverse contribution.

The checker partitions $r>1$ into cells $(l/D,u/D]$ of width $1/D$ up to 123, then width 1 up to 3000, then a tail. For the finite cells, $T$ decreases (differentiate its square) so $T(l/D)$ gives an upper bound. The reverse starting capacity is at least $2-u/(5D)$ if $l<4D$ and 2 otherwise. The reverse end allocation is at most $H_{\lfloor(D^2-1)/l\rfloor}/U$. These bounds and $r\le u/D$ give a lower bound for $r^{-3/2} k_{ba}$. The checker rounds $UT$ up, rounds the reverse contribution in the same units down, and squares the positive part of the difference. Call the resulting integer $K_i$. On the tail $T(r)\le 1+1/r\le1+1/3000$ by squaring for $r\ge3000$. There the checker drops the reverse contribution and any extra capacity.

Starting at the end, work backwards at all positions with $r>1$. Use as capacity a lower bound in integer units $U$, rounding any increments down. If the remaining allocation at the next cell (ratio $r+1$) is at least $F/U$, take $h=\lceil K_i/F\rceil/U$. This ensures (2). The map to the next cell is checked by rational endpoint inclusions. The code checks positivity of the remaining allocation and the $H_i$ bounds whenever $j>0$. Thus the reverse contributions used above are justified simultaneously, without needing to iterate across runs. For lengths below 26 the last $L$ positions of the zero-charge check for length 26 suffice.

## 2. A group inequality

For a finite ordered list of nonnegative numbers $y_i$, put $V=\sum_i y_i^2$, $\beta=20/111$, $f=0.535$. Then
$$
 f V^{3/2}\le\sum_i y_i^3+\beta\sum_{i<j}y_i^2 y_j. \tag{3}
$$
To prove this append one value $y$, and let $t\in[0,1]$ be the ratio of the previous Euclidean norm to the new one. The zero list is immediate. The induction step after normalizing the new norm to one is
$$
 f(1-t^3)\le\sqrt{1-t^2}\,[1-(1-\beta)t^2].
$$
Both sides are nonnegative. Squaring and cancelling $1-t$ for $t<1$ reduces this to
$$
 f^2(1-t)(1+t+t^2)^2\le(1+t)(1-91t^2/111)^2.
$$
The routine check_group proves this using 10,000 equal rational intervals. It uses the larger endpoint value of each nonnegative factor on the left and the smaller on the right. At $t=1$ the original induction step is equality.

For a group of charged sites of step $a$, use $y_i=z_b$ in increasing order of $b$. With $g$ its group charge, $V$ the sum of their squares, and any $Q_a>0$, AM-GM and (3) give
$$
 3g z_a V
 \le \frac{4g^3}{f^2 Q_a^2}z_a^3+fQ_a V^{3/2}
 \le \frac{4g^3}{f^2 Q_a^2}z_a^3+
 Q_a\left(\sum_b z_b^3+\beta\sum_{b<d} z_b^2 z_d\right). \tag{4}
$$
The first inequality is $3(XY^2)^{1/3}\le X+2Y$ with $X=4g^3 z_a^3/(fQ_a)^2$ and $Y=fQ_a V^{3/2}/2$.

## 3. Bounds on the number of edges

Let $N=103$. For any $t$ distinct runs on $m$ sites with $e$ edges in total, their directed edges are distinct, since an edge determines its step and its run. Number the sites by increasing rank. The sum of rank gaps along each run is at most $m-1$ by telescoping. At most $(m-j)_+$ edges have rank gap $j$. For any positive integer $h$,
$$
 he\le t(m-1)+\sum_{1\le j<h}(h-j)(m-j)_+.
$$
Let $R(m,t)$ be the minimum of the corresponding integer upper bounds for $e$ over $1\le h\le14$.

Fix $b\in S$. Consider $t$ runs with steps $a<b/14$. They may share steps. If a length-$l$ run of step $b$ exists, call it $P$ and put $m=N-l$. Each selected run with $d$ edges meets $P$ at most $1+\lfloor d/15\rfloor$ times, because between two such sites there must be at least 15 steps of size $a$. Hence the number of incidences with $P$ is at most $J=t+\lfloor e/15\rfloor$. We have
$$
 e\le R(N,t),\qquad e+l-1\le R(N,t+1),\qquad
 e\le R(\min(N,m+J),t).
$$

A further estimate distinguishes the edges meeting $P$. The **interval** from the first to last site of a run with $d$ edges contains at most $1+d/14$ sites of $P$, since its length is $da$. Thus the sum of rank gaps in the full support across all selected runs is at most $tm+\lfloor e/14\rfloor$. At most $2J$ edges touch $P$, each contributing at most $h-1$ to the sum of the positive deficits $(h-\text{gap})_+$. For all other edges delete $P$ and compress ranks. This can only increase the positive deficits, and at most $m$ sites remain. We obtain
$$
 he\le tm+\lfloor e/14\rfloor+2(h-1)J
      +\sum_{1\le j<h}(h-j)(m-j)_+ . \tag{5}
$$
The checker uses $1\le h\le11$. This argument distinguishes the spacing of actual intersections from the number of sites inside an interval.

Let $E(l,t)$ be the largest allowed edge count from these tests, or zero if none is positive. For $l=0$ use just $R(N,t)$, independently of any fixed run.

## 4. Paying for the groups

Only runs of length at least 27 charge anything. Give a length-$l$ run a price $q_l>0$, and let $Q_a$ be the sum of these prices for all such runs of step $a$. Put
$$
 I_b=\sum_{\substack{a\in S\\a<b/14}}Q_a,\quad B=3.33,\qquad
 W_l=g_l^3\left(1+(\mathrm{rate}(l)/100)^3\right).
$$
For a fixed $b$, sort all runs in $I_b$ in nonincreasing order of length. For any step-$b$ run of length $l\ge27$, every prefix of $t$ runs has at most $E(l,t)$ edges. The same holds for $l=0$ regardless of support. Let $U_l$ bound the sum of prices over all nonincreasing length lists satisfying these prefix bounds.

The routine worst computes this maximum. After $n$ entries totaling $e$ edges and last length $p$, the next length $k$ lies between 27 and $\min(p,E(l,n+1)-e+1)$. Stopping gives zero more cost. All prices are positive, so when a feasible extension exists it suffices to maximize over those extensions. The checker represents prices and bounds in millionths and verifies
$$
 U_0\le B,\qquad q_l^2(B-U_l)f^2\ge 4W_l\quad (27\le l\le103).
$$
The iteration that finds prices is only a search. The final checks re-evaluate these inequalities using the stabilized prices. The verified $U_0$ is $3.247618$.

For step $a$ with $Q_a>0$, sum the first terms of (4) over its groups. Using $I_a\le U_l$ for every contributing run of this step, their total coefficient on $z_a^3$ is at most
$$
 \frac{4\sum_{\mathrm{runs}} W_l}{f^2 Q_a^2}
 \le (B-I_a)\frac{\sum_{\mathrm{runs}} q_l^2}{Q_a^2}
 \le B-I_a .
$$
When $Q_a=0$ there is no outgoing cost. For fixed $b$ and fixed step there is at most one group containing $b$. Thus the remaining cubic cost in (4) on $z_b^3$ is at most $I_b$, and each directed pair $z_b^2 z_d$ costs at most $\beta I_b\le\beta B=0.6$. Only $b<d\le4b$ occur. Consequently the entire left side of (4), summed over groups, is at most
$$
 3.33\sum_b z_b^3+0.6\sum_{b<d\le4b} z_b^2z_d.
$$
Divide by three and substitute in (1). This proves the claimed support-restricted estimate.

There is a strict remainder. For nonempty support let $n=\max S$. No step $b\ge n/26$ can give 27 sites, since they would span at least $n$. Thus $Q_b=0$ at those steps. Keeping the unused budget there and on all the directed pairs yields
$$
 2AE_3-C\ \ge\ \frac{0.082382}{3}
 \left(\sum_{26b\ge n} z_b^3
       +\frac{20}{111}\sum_{b<d\le4b} z_b^2z_d\right)>0.
$$

## Remaining issue

Nothing above bounds the number and length of active runs for arbitrarily large supports. The price inequalities use $N=103$ essentially. One possible next step is to bound the actual shared costs of overlapping groups, using the fact that both endpoints of a charged pair must lie in the same progression.
