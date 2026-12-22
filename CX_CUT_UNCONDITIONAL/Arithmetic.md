# Unconditional bounds for CX_CUT

22 December 2026 · main · CONJECTURE_TEST · Discussion

**The arithmetic target.** For every integer $1\le m\le115$, the original divisor sums for the concrete core and for **every** registry satisfy
$$
 \boxed{|D_{\rm core}(m)|<320m^3,\qquad
        \forall S,\quad |D_S(m)|<320m^3.}
$$
This includes the envelope $S=\mathrm{univ}$. No conjectural input, zero-location hypothesis, analytic realization, detection lemma or coverage theorem is used. Below index 290 the selector uses the ordinary rational row in every even slot. Thus the finite full-registry result does not test the additional systems.

| Additional conclusion | Range |
|---|---|
| $D_S(m)=D_T(m)$ for all registries $S,T$ | $m<290$ or $m$ odd |
| $\lvert D_S(m)-D_T(m)\rvert<64m^3$ | $1\le m\le28{,}129$ |
| $\lvert D_S(m)-D_T(m)\rvert<320m^3$ | $1\le m\le29{,}869$ |
| $\lvert M_f(k)\rvert<256C_fk^3$ for every nonconstant monic $f\in\mathbb Z[X]$ | $1\le k\le130$ |
| Same row inequality for $X^3-2$ | $1\le k\le144$ |
| Explicit finite degree and height reduction for the polynomial inequality | Each fixed $k\ge100$ |

A difference bound measures the effect of changing the registry. It does **not** give the total bound beyond 115. The cubic statement concerns the filtered row of $X^3-2$. It does not assert the splitting inequality CX_CUBIC.

**Evidence.** Paper derivation with reproducible integer checks. The accompanying archive contains static Lean proof candidates for the registry identity, the integer comparisons and the reductions, declarations for the analytic targets, the exact checks and their outputs. Native Lean verification is outstanding. The proof of the analytic bounds has not been transcribed into Lean.

## 1. Objects and the exact registry identity

Use the definitions grouped in UniversalRows.lean. For a sequence $R$ of rows let
$$
 D_R(m)=\sum_{j\mid m}\frac{M_{R(j)}(m/j)}{C_{R(j)}}\quad(m\ge1),
\qquad
 M_r(k)=13\sum_{2\le n\le N_k}\frac{b_{r,k}(n)}{n^7}P_k(13\log n)-\epsilon_r E_k,
$$
where $C_r$ is the row cost, $\epsilon_r$ is its pole flag, $E_k=2-(-6/7)^k-(-7/6)^k$, and
$$
 N_k=\lceil 3^{4k/9}\rceil,\qquad
 P_k(x)=\sum_{i=0}^{k-1}\binom{k}{i+1}\frac{(-x)^i}{i!}.
$$
The test $(n-1)^9<3^{4k}$ gives precisely this upper limit, since $N_k\le2^k$. Use $R=\mathrm{coreRows}$ for $D_{\rm core}$ and $R=\mathrm{UniversalRows}(S)$ for $D_S$. The latter puts core row $h$ at $2h-1$, and $\mathrm{pick}(S,u)$ at $j=2(u+1)$. In an unoccupied slot, pick returns the ordinary rational row.

For an atom of degree $d\ge1$ and conductor $Q\ge1$,
$$
 C=1+d+\left\lceil\log_2\left(Q\prod_i(2+|\mu_i|)\right)\right\rceil\ge1+2d\ge3.
$$
In the project's Mathlib version the natural-number encoding is the identity and the product encoding uses Nat.pair. Its value at $(a,b)$ is $b^2+a$ if $a<b$ and $a^2+a+b$ otherwise. Both formulas give a value at least $a^2+a$ and at least $b^2$. The cell starts with the cost and the code encodes the pair (order, cell). Hence
$$
 \mathrm{code}(r,k)\ge (C^2+C)^2,\qquad
 j\ge2\big((C^2+C)^2+1\big)\ge290
$$
for any occupied even slot. This lower bound does not assert that 290 is attained. If $m<290$, every contributing even slot is unoccupied. If $m$ is odd, every divisor is odd. This proves the identity in the table for the actual encoding, including every odd index. In particular **the empty registry suffices to prove the full prefix**. Its sum uses the interleaved indexing and differs in general from the core sum.

## 2. A bound for the unfiltered kernel

Set $b=7/6$, $a=15/11$ and $L=\log n$ for $n\ge2$. The two estimates needed below are
$$
 \left|13n^{-7}P_k(13L)\right|\le
 \min\left(\frac{3b^k}{n\sqrt L},\frac{21a^k}{10n^{3/2}\sqrt L}\right). \tag{1}
$$
To prove them set $s=\phi(z)=7+13z/(1-z)$ on $|z|<1$. Expanding the exponential, the coefficient of $z^k$ in $z(1-z)^{-2}\exp(-xz/(1-z))$ is $P_k(x)$ by the binomial series. Thus the kernel on the left of (1) is the absolute value of
$$
 [z^k]z\phi'(z)n^{-\phi(z)}.
$$
Under $s=\phi(z)$ the circle $|z|=r$ becomes a circle with leftmost point $\sigma=(7-6r)/(1+r)$ and radius $R=13r/(1-r^2)$. In the Cauchy integral $\phi'(z)\,dz=ds$. The coefficient is bounded by
$$
 r^{-k}n^{-\sigma}R I(RL),\qquad
 I(t)=\frac1\pi\int_0^\pi e^{-t(1-\cos u)}\,du.
$$
For $0\le u\le\pi/2$, concavity of sine on $[0,\pi/4]$ gives $1-\cos u\ge4u^2/\pi^2$. On the rest of the interval use $1-\cos u\ge1$. Extending the first integral to infinity gives
$$
 \sqrt t I(t)\le\frac{\sqrt\pi}{4}+\frac{\sqrt t}{2}e^{-t}<\frac9{20}\quad (t\ge13).
$$
Indeed $\pi<22/7$ and the second term decreases there. The radii $6/7$ and $11/15$ respectively give $(\sigma,R)=(1,42)$ and $(3/2,165/8)$. Both have $RL\ge13$ since $\log 2>2/3$. Substitution proves (1).

## 3. Elementary prime estimates

Let $\Lambda$ be the von Mangoldt function, $B(x)=\sum_{2\le n\le x}\Lambda(n)/n$ and $\psi(x)=\sum_{n\le x}\Lambda(n)$. We use
$$
 B(x)\le\log x+1.4\quad(x\ge2),\qquad
 B(x)\le\log x+0.5\quad(x\ge100),\qquad
 B(k)\ge\log k-1\quad(k\in\mathbb N,\ k\ge1).
$$
Here are details. Induction gives $\psi(h)\le h\log4$. For $h=2v$ use $\psi(2v)-\psi(v)\le\log\binom{2v}{v}\le 2v\log2$. For $h=2v+1\ge3$ use $\psi(2v+1)-\psi(v+1)\le\log\binom{2v+1}{v}\le2v\log2$, since the two middle terms are equal. The first inequalities follow by the prime-power exponents in the factorial ratios, each summand being nonnegative and equal to one on the indicated interval. The base case is $h=1$.
For $h=\lfloor x\rfloor$, the identity $\log(h!)=\sum_{n\le h}\Lambda(n)\lfloor h/n\rfloor$ bounds $B(h)$ between $\log(h!)/h$ and $(\log(h!)+\psi(h))/h$. Apply the integral bounds
$$
 h\log h-h+1\le\log(h!)\le h\log h-h+1+\log h
$$
and also $\log(h!)\le h\log h$. For $h\ge100$ use $(1+\log h)/h<0.06$.

Write $T=\log N_k$ and $W_k=2\sqrt{(k+1)/2}+2$. We have $T\le(k+1)/2$ always and $T\le k/2$ for $k\ge100$. In fact $4\log3/9<22/45$, and the ceiling adds at most $\log(1+3^{-4k/9})<1/2$ since $3^{4/9}>8/5$. Partial summation gives
$$
 \sum_{2\le n\le N_k}\frac{\Lambda(n)}{n\sqrt{\log n}}
 \le 2\sqrt T-\sqrt{\log2}+1.4/\sqrt{\log2}\le W_k. \tag{2}
$$
For $k\ge100$ write $u=\log k$. Using $B(x)-B(k)\le\log x-u+1.5$ for $x\ge k$, partial summation on $(k,N_k]$ gives
$$
 \begin{aligned}
 \sum_{k<p\le N_k}\frac{\sqrt{\log p}}p
 &\le2(\sqrt T-\sqrt u)+1.5/\sqrt u
 \le 2\sqrt{k/2}-3.5,\\
 \sum_{k<p\le N_k}\frac1p
 &\le\log(T/u)+1.5/u.
 \end{aligned} \tag{3}
$$
Here $u>4.5$ and $N_k>k$ in this range. In each line the prime sum is bounded by including all powers, then integrating the decreasing weight $(\log x)^{-1/2}$ or $(\log x)^{-1}$ against $B$. The same argument starting at $2^-$ yields (2).

## 4. The actual divisor sums through index 115

For $m\le115$ the $j=1$ contribution in both sums is exactly the rational row divided by 4. Its coefficient is $\log p$ on primes $m<p\le N_m$ and zero otherwise. The pole correction is at most $b^m+3$ in absolute value. By (1), (2) and (3), the absolute normalized contribution is at most
$$
 \frac{c_m b^m+3}4,\qquad
 c_m=\begin{cases}55&m<100,\\37&100\le m\le115.\end{cases}
$$
Indeed $W_m<18$ in the first range and $2\sqrt{m/2}-3.5<12$ in the second.

For every contributing $j\ge2$, put $k=m/j\le57$. The row is either an ordinary rational row or a core row. In each case $|b_{r,k}(n)|/C_r\le\Lambda(n)/2$ on the retained window.

* For the rational row this follows from $C=4$.
* For a monic polynomial of degree $d\ge1$, the reduction is monic over every prime field. It has at most $d$ distinct roots. Since $\log p/k\le\log 2<0.7$, the absolute filter is below 6, and the cost is at least $12d$.
* For Gaussian power $r\ge1$, each ordered positive solution $s^2+t^2=p$ contributes a real part of $(s+it)^{4r}/p^{2r}$ of modulus at most one by the recurrence in CutConstruction.gReal. There are at most two solutions. Indeed $s/t$ is a square root of $-1$ modulo $p$ and is injective on the positive solutions, since the determinant of two such vectors has absolute value strictly below $p$ and must vanish for equal ratios. The cost is $2r+6\ge8$.
* In the level-one row with core index $h=4+3s$, weight $w=12+2s$ and dimension $d_w$, only $p\le N_{\lfloor115/h\rfloor}$ can occur. The interleaved index $2h-1$ only shortens this range. Direct integer computation gives $\mathrm{traceTp}(w,p)^2\le4d_w^2p^{w-1}$ throughout it. Dividing by $p^{(w-1)/2}$ and by $1+2d_w(w+3)$ proves the assertion, including dimension zero.

**Finite trace certificate.** The accompanying C++ source evaluates precisely the divisor sums defining $E_4,E_6$, forms $\Delta=(E_4^3-E_6^2)/1728$, and builds the triangular basis and diagonal eliminations in the Lean definitions. Through degree $p d_w$ all coefficients used are exact. For weight 12 only $\Delta$ is needed. The program packs nonnegative coefficients into base $2^{320}$ for $E_4^3$ and $(1-E_6)^2$. Before multiplication it checks that the power of the sum of coefficients is strictly below the base, so no digit carries occur. It reconstructs $E_6^2$ by the binomial identity and checks exact division. The run covered **38 weights and 69,295 weight–prime pairs**, including 365 dimension-zero cases. Its largest cutoff is 865,983. The first 257 packed coefficients were cross-checked by ordinary convolution. No general theorem about Ramanujan coefficients is required.

Now $W_k<13$ for $k\le57$. Only rational rows have a pole, at normalized cost at most $(b^k+3)/4\le b^k$. Each remaining normalized term is bounded in absolute value by $(3\cdot13/2+1)b^k\le21b^k$. The cofactor $k=m/j$ is a distinct integer between 1 and $v=\lfloor m/2\rfloor$. For either sum we obtain
$$
 |D(m)|\le\frac{c_m b^m+3}{4}+21v b^v <320m^3.
$$
After multiplying by $4\cdot6^m$, the last comparison is the integer inequality
$$
 c_m7^m+3\cdot6^m+84v7^v6^{m-v}<1280m^3 6^m.
$$
All 115 comparisons passed. The largest ratio of this majorant to the budget is at most $0.966220968$, at $m=115$. This is an upper bound on the ratio, not a numerical evaluation of the underlying prime sum.

## 5. All orders for changes of registry

Let $K=\lfloor m/290\rfloor$ and let $G(K)=(21/10)W_K+8/3$. For all $S,T$ and all $m\ge1$,
$$
 \boxed{|D_S(m)-D_T(m)|\le G(K)\frac{15}{4}(a^K-1).} \tag{4}
$$
If the index is odd the exact difference is zero. Only occupied even slots in at least one of the registries can differ. Their cofactors are distinct integers $1\le k\le K$. In an atom of degree $d$ the real coefficient is bounded in absolute value by $d\sqrt n\,\Lambda(n)$ by the local root bound, since $n=p^v$ admits only one such prime and exponent. Dividing by $C\ge2d+1$ and applying the second part of (1) and (2) bounds the normalized moment by $((21/20)W_k+4/3)a^k$, including the pole. The fallback rational row satisfies the same estimate by the first part of (1). Subtract two such rows, replace $W_k$ by $W_K$, and sum the geometric series to get (4). This proof uses neither the zeros nor the existence of an effective enumeration of all atoms.

When $1\le K\le102$, $W_K<17$, so $G(K)<39$. The integer checks compare $39(15/4)a^K$ against $64(290K)^3$ for $1\le K\le96$ and $320(290K)^3$ for $97\le K\le102$. Thus up to $m=28{,}129$, a bound $D_\varnothing(m)\le256m^3$ would suffice for the original full upper bound. The present argument does not supply that premise throughout this larger interval.

## 6. The polynomial rows at every order

Put $H=1+\sum_{i<d}|f_i|$, $B_f=d(d-1)H+3$ and $C_f=4d B_f$. If $A_f(p)$ counts distinct roots modulo $p$, then $M_f(k)=\sum_{k<p\le N_k} A_f(p)w_k(p)$ with
$$
 w_k(p)=13L p^{-7}\left(\frac{169}{42}-\frac{13L}{k}\right)P_k(13L),\qquad L=\log p.
$$
The filter gives a sharper coefficient identity than separate bounds on its terms. With $s=\phi(z)$ as in section 2,
$$
 w_k(p)=\frac{13L}{42}[z^k]s(s-1)p^{-s}.
$$
Indeed $s(s-1)=42+169z/(1-z)^2$. Differentiating $p^{-s}$ gives $[z^k]p^{-s}=-(13L/k)p^{-7}P_k(13L)$ for $k\ge1$.

On $|z|=6/7$ parametrize the image by $s=43-42 e^{it}$. Write $\delta=\Re(s)-1=42(1-\cos t)$. Then
$$
 |s-1|^2=84\delta,\qquad |s|^2=1+86\delta,\qquad
 \left|\frac{d\arg z}{dt}\right|=\frac{13}{1+2\delta}.
$$
The last equality follows from $|ds/dt|=42$ and $|z\phi'(z)|=(6/7)|s+6|^2/13$. Cauchy's inequality therefore bounds $p|w_k(p)|/b^k$ by
$$
 \frac{169}{42\pi}\int_0^\pi
 L e^{-L\delta}\frac{\sqrt{84\delta(1+86\delta)}}{1+2\delta}\,dt .
$$
On $0\le\delta\le D<84$ change variables using $d\delta/dt=\sqrt{\delta(84-\delta)}$ and use
$\sqrt{1+86\delta}/(1+2\delta)\le10/3$. Squaring reduces this to $400\delta^2-374\delta+91\ge0$. The integral of $Le^{-L\delta}$ over the positive half-line is one. On $\delta>D$ bound the full square-root fraction by 43, by squaring. Together the two contributions are at most
$$
 \frac{169}{42\pi}\frac{10}{3}\sqrt{\frac{84}{84-D}}+174L e^{-DL}.
$$
For $D=12$ the first term is below 4.9 and the second at most $174/4096$ because $L\ge\log2$ and $L e^{-12L}$ decreases there. For $p>100$ take $D=3$. The terms are below 4.37 and $696e^{-12}<0.03$, using $\pi>3.14$ and $L>4$. Thus
$$
 |w_k(p)|\le\frac{b^k}{p}
 \begin{cases}5& 2\le p\le100,\\ 22/5& p>100\quad\text{(sharper bound)}.\end{cases}
$$

For $k<100$, $\sum_{p\le N_k}1/p\le B(N_k)/\log 2\le(50+1.4)\cdot3/2$. Consequently $|M_f(k)|\le386d b^k$. For all $k\ge100$, (3) gives the stronger uniform bound
$$
 \boxed{|M_f(k)|\le d b^k F(k),\qquad
 F(k)=\frac{22}{5}\left(\log\frac{k}{2\log k}+\frac{1.5}{\log k}\right).} \tag{5}
$$
In $100\le k\le130$ use $\log(65/4.5)<2.68$ to get $F(k)<13.3$. Up to $k=144$ use $\log(72/4.5)<2.8$ to get $F(k)<14$. Since $256 C_fk^3=1024d B_fk^3$ and $B_f\ge3$, the integer comparisons $386b^k<3072k^3$ for $1\le k<100$ and $13.3 b^k<3072k^3$ for $100\le k\le130$ prove the monic result. For $f=X^3-2$ we have $H=3$, $B_f=21$, $C_f=252$ and $14b^k<1024\cdot21 k^3$ for $131\le k\le144$.

**Exact reduction at later orders.** For any fixed $k\ge100$, a violation of the original one-sided row bound requires
$$
 d(d-1)H+3<\frac{b^k F(k)}{1024 k^3}.
$$
At $d\ge2$ this bounds the degree, the height, and every lower coefficient, giving a finite set. Every monic linear polynomial has one root at each prime and cost 12, so the single representative $X$ covers all of them. Checking these rows is equivalent to checking every monic row at this order. A coarser fully rational box follows from $F(k)\le5k$. This reduces the set of polynomials. The moment comparisons still involve real logarithms. The exponential $b^k$ prevents (5) from proving the entire cubic budget at all orders.

## 7. What remains

The original one-sided predicates CX_CUT_CORE and CX_CUT_FULL each reduce to their unchanged inequalities at **all $m\ge116$**. Even the $j=1$ rational row remains in this tail. Removing a finite prefix supplies no estimate at large orders. The infinite tail, the analytic detection step and coverage of the intended universal family remain distinct questions.

See [the module guide](README.md) for the proof boundaries and source layout. The arithmetic checks are independent of Lean.
