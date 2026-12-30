# From the fixed-length estimate to the exact Lean statement

This is the paper argument accompanying the source. It uses Appendix A of CollatzParitySwitch_Derivation_r5.txt, reproduced as BXM_r5.txt. The word-to-histogram conversion in section 1 now has a Lean candidate. The decay estimate itself is still open in Lean. The other sections describe the proposed Lean reductions. No numerical experiment is used as a proof.

Use the shortcut $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Write $M(n)=\min_{k\ge0}T^k(n)$ and $h_t(n)=\#\{0\le i<t:T^i(n)\text{ odd}\}$. The start itself is included. The desired bound is

$$
\sup_{X\in\mathbb N}
\sum_{\substack{2\le n\le X\\ M(n)>\lfloor(\log n)^{20}\rfloor}}
\frac1n < \infty .
$$

## 1. The finite histogram and the paper mixing argument

Set $Q=2^t$, $P=3Q$ and $r_h=3^h$. For $1\le a\le P$ form the pair
$u=(h,v)$ with $h=h_t(a)$ and $v=T^t(a)\bmod 3r_h$.
Write $F_u$ for its multiplicity and $R_u$ for the multiplicity with $a\equiv2\pmod3$. Define

$$
\Delta_t=\sum_u (3R_u-F_u)_+ .
$$

All these operations are the natural-number definitions in Histogram.lean. In particular subtraction is truncated. The test which takes the value 1 exactly when $3R_u>F_u$ shows why this is the exact error in the corresponding one-sided inequality for bounded tests.

The first $t$ parities are constant on a class modulo $Q$. For any $i$, replacing $a$ by $a+2^i$ preserves the first $i$ parities and adds the odd integer $3^{h_i(a)}$ at time $i$. Thus the two lifts give the two next bits. Induction gives every length-$t$ word once modulo $Q$. In $[1,P]$ each word occurs once in each class modulo 3 since $Q$ is coprime to 3.

Read the bits in reverse order $b_1,\dots,b_t$, and set $H_i=b_1+\cdots+b_i$ with $H_0=0$. Expanding the steps gives

$$
Q T^t(a)=3^{H_t}a+QZ_t,\qquad
QZ_t=\sum_{i=1}^t b_i3^{H_{i-1}}2^{t-i}.
$$

Work modulo $3^{h+1}$ when $H_t=h$. Let $\nu_h$ be the subprobability law of $Z_t$ and this count, with total mass $\Pr(H_t=h)$. Let $P_h$ average a function over the three lifts of each class modulo $3^h$. For starts $2\bmod 3$ the offset is translated by $c_h=2\cdot3^h Q^{-1}$ in this ring. For all starts, the three translates give exactly the three lifts. Hence

$$
R_{h,v}=Q\nu_h(v-c_h),\qquad
F_{h,v}=3Q(P_h\nu_h)(v).
$$

Translation by $c_h$ fixes $P_h\nu_h$ and just permutes each triple. As $\sum_u(3R_u-F_u)=0$, the positive part is half the absolute sum. Consequently

$$
\boxed{\Delta_t=\frac{3Q}{2}
\sum_{h=0}^t\|\nu_h-P_h\nu_h\|_1.}
$$

This also covers $h=0$. The norm here is the sum of absolute values over the whole residue ring. Entries absent from the Lean support contribute zero. Apply r5 (28) at $A=100011$ and round the implicit constant multiplied by $3/2$ up to an integer. This gives FixedLengthMixing, namely $t^{100011}\Delta_t\le C2^t$ for all $t\ge T_0$.

## 2. Precision and transfer to an arbitrary cutoff

For scale $j$ write
$t=\lfloor 2^j/4\rfloor$, $D=2^{100010j}$, $B=2^{1000000j}$, $U=2^{2^j}$. If $j\ge C+T_0+200022$ then $t=2^{j-2}\ge T_0$ and $t^{100011}\ge D2^C\ge DC$. This gives HistogramBound, $D\Delta_t\le 2^t$ eventually. Precision.lean uses the positive factor $2^C$ to avoid a division by zero.

For $Y\ge U$ let $L=\lfloor Y/P\rfloor$ and let $g$ be any indicator on endpoints. The full periods have starts $a+Pk$ where $1\le a\le P$, $0\le k<L$. They give the same input residue and

$$
T^t(a+Pk)=T^t(a)+3r_h k.
$$

The affine upper bound $Q T^t(a)\le r_h(a+Q)$ implies $T^t(a)\le4r_h<6r_h$. Replacing $T^t(a)$ by $v$ shifts the progression by at most one place, so at most one hit is lost or gained. Put $W(h,v)=\sum_{k<L}g(v+3r_hk)$. It is between zero and $L$. Let $A$ and $A_2$ count all hits and hits from class 2 up to $Y$. The incomplete period costs at most $P$. Thus
$A_2\le \sum R_uW(u)+2P$ and $\sum F_uW(u)\le A+P$. It follows that

$$
3D A_2\le D A + LQ +7DP\le D A+Y,
$$

since $3LQ\le Y$ and $14DP\le Y$ for $j\ge64$. The latter follows from $DQ B\le Y$ and $B\ge42$. The exponent check is $1100010j+t\le2^j$.

Take $g(z)=1_{M(z)>B}$. Every survivor is a hit. A hit that was not a survivor visited $[1,B]$ before time $t$ and hence started at most $2^tB$, since $n\le2^i T^i(n)$. This costs at most one more $Y$ after multiplication by $D$. Writing $N(x)=\#\{1\le n\le x:M(n)>B\}$ gives
$3DN_2(Y)\le DN(Y)+2Y$.

## 3. Short samples

For the shell $[2^k,2^{k+1})$ flag starts with $10000h_k>6309k$. The sum of $6309^{h_k}3691^{k-h_k}$ on this shell is $10000^k$, by pairing the two lifts. Raising the minimum weight on the flagged set to the power 50000 and using

$$
10000^{50000}\le 2^{47499}6309^{31545}3691^{18455}
$$

gives $\#\mathrm{flagged}^{50000}\le2^{47499k}$. In particular the flagged count times $2^{50020j}$ is at most $2^k$ for $k\ge1000000j$.

Off the flagged set, $T^k(n)<3\cdot3^{h_k}$ and $3^{37854}\le2^{59998}$. Thus for $k\ge120000$, $(T^k(n))^{60000}\le2^{59999k}$, giving a visit below $2^k$. For a survivor with $n<2^r$, stop at the first such visit and restart in a smaller shell. Induction on $r$ reaches a flagged record minimum $y>B$ in at most $r^2$ steps. The first-visit rule ensures that all earlier values are at least $y$. This argument uses no independence between blocks.

At fixed time $s$, odd count $h$ and record $y$, expansion gives $y-s/3\le3^h n/2^s\le y$. Indeed the multiplier from each earlier input to the record is at most one by positivity, and an odd additive term contributes one third of that multiplier. For $s\le y$ two such starts $a\le b\le x$ satisfy $(b-a)2y\le sx$. There are at most $1+sx/(2y)$ starts. For $x<U$ take $r=2^j$, $S=2^{2j}\le B$. Summing over the at most $(S+1)^2$ possible pairs of times and odd counts, each fixed $y$ costs at most $(S+1)^3x/y$. Summing the flagged site counts over at most $2^j+1$ shells yields

$$
2^{50001j}N(x)\le 8x,\qquad x<U,\quad j\ge1.
$$

Here $(2^j+1)(2^{2j}+1)^3\le 8\cdot2^{19j}$. This part is independent of the mixing bound.

## 4. Propagation and the final reciprocal sum

Write $l=\lfloor x/2\rfloor$, $r=\lfloor(3x+1)/2\rfloor$. Even survivors inject into survivors up to $l$. Odd survivors inject into class 2 up to $r$. For $x\ge U$ use section 2 at $Y=r$, giving $3DN(x)\le3DN(l)+DN(r)+2r$.

Put $m(x)=DN(x)/x$ for $x>0$ and $m(0)=0$. Then $0\le m\le D$. Using $2l\le x$, $2r\le3x+1$, $m(r)\le D\le x$ and $r\le2x$ gives
$2m(x)\le m(l)+m(r)+4$. Also $lr\le(7/8)x^2$ for $x\ge2$ and $\log(7/8)\le-1/8$.
For $s(x)=m(x)-64\log x$ with $\log 0=0$ in Lean, this implies
$2s(x)\le s(l)+s(r)-4$. The short-sample bound supplies $s(x)\le C_0=8\cdot2^{50009j}$ below $U$. Induction on $n$ gives $s(x)\le C_0+\max(0,D-n)$ simultaneously for all $x$. Take $n=D$.

Put $b_j=2\cdot2^{50000j}$. For $x\le2^{b_{j+1}}$ this yields
$2^{50001j}N(x)\le C_1x$ where $C_1=8+128\cdot2^{50000}$. In the shells $b_j\le k<b_{j+1}$ every $n\ge2^k$ satisfies $\lfloor(\log n)^{20}\rfloor\ge B$ since $\log2\ge1/2$. Such an exceptional start is a survivor. Its shell costs at most $2C_1/2^{50001j}$ in reciprocal weight. The band therefore costs at most $4 C_1 2^{50000}2^{-j}$. The sum over all sufficiently large $j$ is geometric. The finitely many earlier starts cost a finite amount. This supplies one uniform real bound for the stated unnormalized sum, including $X=0$.

The proof concerns the moving threshold only. In particular $2$ belongs to the exceptional set. There is no conclusion here about convergence of every orbit or a fixed-threshold density.
