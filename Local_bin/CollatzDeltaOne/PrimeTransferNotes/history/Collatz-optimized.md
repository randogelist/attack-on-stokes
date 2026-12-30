# Optimizing the explicit Collatz density floor

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · Mathematical proposal · Numerical checks included · Not checked in Lean**

Write $\delta$ for the natural density of positive integers whose ordinary Collatz trajectory reaches 1. I obtain the following candidate lower bound, using the project's inverse-mass comparison.

$$
\boxed{\displaystyle \delta\ \ge\ \frac{2^k 3^{Ek}}{64\mu\,2^{D_*}}\ >\ 2^{-D_*},
\qquad D_*=2^{22}3^{\,2^{21}},\quad\mu=\tfrac12\log(4/3).}
\tag{1}
$$

Here $E=2^{21}$, $k=2^{21}$ and $h=35{,}000{,}000$. The main gain comes from using squared errors to preserve inverse mass, then a polynomial moment estimate to reach a suitable class. Both arguments require verification before treating (1) as a formal theorem. The bound is extremely small and gives no upper estimate for $1-\delta$ close to zero.

| Parameter | [Previous argument](Collatz-r7-paper.md) | This calculation |
|---|---:|---:|
| First depth of persistent mass $T$ | $2^{39}$ | $2^{26}$ |
| Ternary digits $h$ | $2^{38}$ | $35{,}000{,}000$ |
| Mass guaranteed in that class | $>1/128$ | $>1/16$ |
| Window exponent $E$ | $3\cdot 2^{32}$ | $2^{21}$ |
| Added path length $D_*$ | $2^{34}3^{3\cdot2^{32}}$ | $2^{22}3^{2^{21}}$ |

The ratio of the two window exponents is exactly 6,144. The multiplier outside the power of 3 also drops by a factor of 4,096. This compares parameters of the lower bounds. It gives no estimate of the actual value of $\delta$. The [companion program](Collatz-optimized-check.py) checks numerical margins and finite identities. For the project status see the [positive density review](Positive-natural-density.md) and [source snapshot](https://github.com/randogelist/attack-on-stokes/commit/2c3f98d389c222d83b460e896d1293f039b49034).

## 1. Stronger cancellation at fixed weight

### Reduction and notation

Use the shortcut $H(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. This preserves the event of ever hitting 1. A forward parity word $w$ has length $t$, weight $|w|_1$ and offset $o(w)$ given by

$$
2^t H^t(n)=3^{|w|_1} n+o(w),\qquad
o(uv)=2^{\operatorname{len}(u)}o(v)+3^{|v|_1}o(u).
$$

The [word identity](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Block.lean#L33-L54) gives this formula for concatenation. A word is legal at terminal $y$ when $2^t y\equiv o(w)\pmod{3^{|w|_1}}$. The [reverse construction](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Orbit.lean#L112-L159) realizes it at a positive integer whenever $y>0$. Each reverse step doubles or takes the permitted odd predecessor $(2y-1)/3$. The starting integer determines its word uniquely.

Let $M_t(y)$ sum $3^{|w|_1}/2^t$ over all legal words ending at $y$. Then $W_t=M_t(4)$ is the project's [inverse weight](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Inverse.lean#L16-L28). The [mass comparison](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Inverse.lean#L135-L155) and [density limit from shell mixing](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Assemble.lean#L21-L39), applied as in [the positive-density argument](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Close.lean#L98-L108), imply

$$
W_t\ge c\ \text{eventually}\quad\Longrightarrow\quad\delta\ge c/(4\mu).
\tag{2}
$$

The plan is to make $M_q(Y)>1/16$ uniformly on a whole residue class for every $q\ge T$. Summing the contribution over all suitable classes and allowing both parities for most odd-step positions then gives (1).

Use $e(x)=\exp(2\pi\mathrm i x)$ and $e_D(a)=e(a/D)$. For $3\nmid z$, put $D=3^{i+1}$ and

$$
F(t,i,z)=2^{-t}\left|\sum_{\operatorname{len}(w)=t,\ |w|_1=i} e_D(z\,o(w))\right|.
$$

This is [coeff](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Pair.lean#L16-L47) after cancelling the common factor $3^j$ from the frequency and denominator when the total weight is $i+j$. Define

$$
B(x)=\begin{cases}x/2&0\le x\le10,\\
5+0.165(x^2-100)&x\ge10.\end{cases}
\qquad U(i)=2^{-B(\log_2 i)}\ (i\ge1),\quad U(0)=1.
$$

I claim that

$$
F(t,i,z)\le U(i).
\tag{3}
$$

Induct on $t$. Write $p_n(j)=2^{-n}\binom nj$ with zero values off its support. The central atom of $p_{2a}$ is at most $(3a+1)^{-1/2}$ by induction using consecutive ratios. The central atom at odd $n$ equals the one at $n+1$, so $\max p_n\le1/\sqrt{1.5n}$ for $n>0$. At fixed $i\ge1$ the maximum over lengths occurs at $2i-1,2i$. Thus the raw binomial bound proves (3) for $i\le1024$, including the trivial $i=0$ case. For $i>1024$ and $t<1.7i$ use $p_t(i)\le\exp(-0.026i)\le U(i)$. Indeed the one-sided fair-coin tail for excess $z$ over the mean in $n$ trials is at most $\exp(-2z^2/n)$ by $\cosh(v/2)\le e^{v^2/8}$. The comparison holds at 1024 and $0.33\log_2(i)/i<0.026$ decreases thereafter.

### How to remove a suffix

Assume $t\ge1.7i$. Let $Z$ be the centered representative of $z2^t\bmod D$, and let $\ell=\nu_2(Z)$. This is finite since $3\nmid z$. In particular $\ell\le(i+1)\log_2 3-1$. For a suffix $w$ of length $N$ and weight $s$ its phase in the split coefficient is

$$
e_D(Z\,2^{-N}o(w)),
$$

with the inverse of 2 taken modulo $D$. The remaining coefficient has length $t-N$, weight $i-s$ and denominator $3^{i-s+1}$. It depends on $s$ alone for fixed $N$. Terms with $s>i$ are zero. Thus one may sum suffix phases at fixed weight **before** taking absolute values. The normalized sum of those absolute values over weights will be called $G$. A restriction on the total removed weight can only lower this sum. For the excluded weights we may instead use their original binomial probabilities.

If $s\le qi$ with $q<1$, put $x=\log_2 i$, $\lambda=-\log_2(1-q)$. The induction cost is bounded by

$$
\frac{U(i-s)}{U(i)}
\le 2^{B(x)-B(x-\lambda)}\le 2^{0.33x\lambda}.
\tag{4}
$$

The second inequality uses the largest slope on $[0,x]$. For any $N\le ni$ and $q>n/2$, the price of excluded weights in units of $U(i)$ is at most $2^{B(x)}\exp(-2i(q-n/2)^2/n)$.

### Small values of the divisibility index

For $\ell=0$ remove two bits. If $b$ represents $Z/4$ centered modulo $D$, then $4b-Z$ is a nonzero multiple of $D$ since $Z$ is odd. Hence $|b|\ge D/8$. The two mixed words give $G\le(1+\cos(\pi/8))/2<0.962$. Even after multiplication by $(1-2/1024)^{-3.3}$ this is below one. For a fixed number $c<i$ of removed bits the upper cost $(1-c/i)^{-0.33\log_2 i}$ decreases for $i\ge1024$, by expanding the negative logarithm.

For $\ell\ge1$, choose integers $r,m,g$ with $r+m=\ell$ and remove $N=\ell+g$ bits. Split the removed word as $AR$, with $R$ the last $r$ bits. Since $Z=2^\ell s_0$ with $s_0$ odd, the exact phase is

$$
e\!\left(\frac{Z\,o(AR)}{D2^N}\right)
e_{2^g}\!\left(-s_0D^{-1}o(AR)\right).
\tag{5}
$$

The second inverse is modulo $2^g$. To check the identity, choose an integer $k$ with $s_0+kD\equiv0\bmod 2^g$ and write the exponent as $(s_0+kD)o(AR)/(D2^g)$.

Freeze $R$ and replace the first factor by $e(Z\,o(R)/(D2^r))$. The average absolute error is at most

$$
\sqrt{2\pi}\,\sqrt{(m+g)/4}\,\rho^r,\qquad
\rho=\frac{1+\sqrt3}{2\sqrt2}<0.966.
\tag{6}
$$

Indeed $|e(u)-1|\le2\sqrt{\pi|u|}$, $|Z|/D\le1/2$, and the discarded part of the normalized offset is $3^{|R|_1}2^{-r}o(A)2^{-(m+g)}$. Independence and $\mathbb E[o(A)2^{-(m+g)}]=(m+g)/4$ give (6) by Cauchy–Schwarz. The mean follows at once from the offset recurrence for a fair bit. Taking absolute values after grouping by weight increases the bound by at most this mean error. No independence of bits along an actual long orbit is used.

Use the following three choices. Each bound for $G$ can be obtained by summing absolute values separately for each frozen $R$ and then averaging. This upper bounds grouping by the total weight.

| $\ell$ | $m,g$ | Upper bound on $N$ | Upper bound on $G$ | Cap $q$ up to $i=1536$ |
|---|---:|---:|---:|---:|
| 1–99 | 1, 1 | 100 | .697 | .080 |
| 100–199 | 1, 1 | 200 | .570 | .135 |
| 200–511 | 32, 1 | 512 | .165 | .350 |

For the first row the mixed-pair multiplier is $|\sin(\pi Z3^{|R|_1}/(D2^{\ell+1}))|$, since the two signs are opposite. Its mean is at most $\pi/8$ by $\mathbb E3^{|R|_1}=2^{\ell-1}$. This gives $G\le1/2+\pi/16$. For the other rows the sign in (5) depends on the first bit of $A$ only. At each weight the ideal signed mass is half a binomial first difference. Its absolute sum is $\max p_m$. Adding (6) gives $1/2+\sqrt{\pi}\,(.966)^{99}$ and $1/7+\sqrt{33\pi/2}\,(.966)^{168}$ respectively.

Up to $1536$ use (4) at $x=\log_2 1536$ and the tail with $n=N_{\max}/1024$, $i=1024$ in the negative exponential and $x=\log_2 1536$ in $B$. Each row costs less than .947. Above $1536$ use the deterministic cost at $1536$ with $c=N_{\max}$. Each product is below .929.

### Longer blocks

For $\ell\ge512$ take

$$
y=\log_2\ell,\quad r=\lceil43y\rceil,\quad m=\ell-r,\quad
g=\lceil y/2\rceil+5,\quad Q_g=2^{g-2}.
$$

Thus $Q_g\ge8\sqrt\ell$ and $N=\ell+g\le1.021\ell<t$ by the bound on $\ell$.

Factor $A$ as a length-$g$ word $v b$ followed by $m$ bits, with $b$ a single bit. Fix the total weight $K$ of $A$. Put $x_v=3^{-|v|_1}o(v)\bmod 2^g$. The second phase in (5) depends on $v b$ through $3^{-|vb|_1}o(v b)\equiv x_v+2^{g-1}b\bmod2^g$. Everything else in that phase is the odd factor $a3^K$ where $a=-s_0D^{-1}3^{|R|_1}$. The normalized contribution at weight $K$ therefore equals, up to a common unit complex factor,

$$
2^{-g}\sum_{\operatorname{len}(v)=g-1}
 e_{2^g}(a3^Kx_v)\,\Delta p_m(K-|v|_1),
\qquad \Delta p(j)=p(j)-p(j-1).
\tag{7}
$$

This difference is the main saving. We kept both signs until their total weights matched.

### Orthogonality after pairing

Set $A_K=2^{-g}\sum_v e_{2^g}(a3^Kx_v)$. Then

$$
\sum_{K\bmod Q_g}|A_K|^2=1/8.
\tag{8}
$$

The $x_v$ are distinct modulo $2^{g-1}$ since $-x_v$ is the unique starting parity class of $v$ modulo $2^{g-1}$. This follows by lifting one bit at a time, or by reducing the affine word identity modulo $2^{g-1}$. The powers of 3 modulo $2^g$ have order $Q_g$ since $\nu_2(3^{2^j}-1)=j+2$ for $j\ge1$. Together with their negatives they give all odd residues, with no overlap modulo 8. The sum of the character of $x_v-x_{v'}$ over odd frequencies is zero for $v\ne v'$ and $2^{g-1}$ on the diagonal. The positive and negative frequency sets give equal square sums by conjugation. This proves (8).

Split $A_K$ into sums $A_{K,j}$ restricted to $|v|_1=j$. The same proof gives $\sum_{K\bmod Q_g}|A_{K,j}|^2=p_{g-1}(j)/8$. Use the identities

$$
\begin{aligned}
\Delta p_m(b)&=2(1-2b/(m+1))p_{m+1}(b),\\
\Delta^2 p_m(b)&=
\frac{4[(m+2-2b)^2-(m+2)]}{(m+2)(m+1)}p_{m+2}(b).
\end{aligned}
$$

The multipliers have root mean squares $2/\sqrt{m+1}$ and $4\sqrt2/\sqrt{(m+1)(m+2)}$ under the indicated binomial laws. The second uses the fourth moment $3n^2-2n$ of a sum of $n$ fair signs. A binomial distribution of either length puts at most $P=1/Q_g+1/\sqrt{1.5m}$ in a residue modulo $Q_g$. Indeed each superlevel set is an interval, with at most its length divided by $Q_g$ plus one points of that residue. Integrate over the level.

In (7) replace the shifts $j$ by $c=\lfloor(g-1)/2\rfloor$. For this common shift Cauchy–Schwarz bounds the sum by $(2/\sqrt{m+1})\sqrt{P/8}$. For the change, telescope $|j-c|$ second differences against $A_{K,j}$. Each has absolute sum at most its root mean square multiplier times $\sqrt{Pp_{g-1}(j)/8}$. Cauchy–Schwarz and $\mathbb E(j-c)^2\le g/4$ give $\sum_j|j-c|\sqrt{p_{g-1}(j)}\le g/2$. This gives the improved estimate

$$
G\le
\sqrt{\frac{P}{2(m+1)}}\left(1+\frac{\sqrt2g}{\sqrt{m+2}}\right)
+\sqrt{\pi(m+g)/2}\,(.966)^r .
\tag{9}
$$

### Uniform numerical verification of (3)

For $v\ge512$ let $w=v-43\log_2 v-1$, $z=(\log_2 v)/2+6$. Define

$$
C(v)=v^{3/4}\left[
\sqrt{\frac{1/(8\sqrt v)+1/\sqrt{1.5w}}{2w}}
\left(1+\frac{\sqrt2z}{\sqrt w}\right)
+\sqrt{\pi(v+z)/2}\,(.966)^{43\log_2 v}\right].
$$

Then $\ell^{3/4}G\le C(\ell)$. This majorant decreases since $w/v$ increases, $z/\sqrt v$ decreases and $1.25+43\log_2(.966)<0$. Also $C(512)<4.5$. For $\ell<i/2$ use $s\le1.021\ell$ and convexity to get $\lambda\le(2\ell/i)\log_2(1/.489)$. Since $x/i$ decreases, the product with (4) is at most $4.5\ell^{-3/4}(2\ell)^{.33\log_2(1/.489)}<.45$.

For larger $\ell$ take the following caps $q$. The last band extends to the actual bound $\ell/i\le1.585+1.585/i$.

| $x$ | $.5\le\ell/i<1$ | $1\le\ell/i<1.5$ | $\ell/i\ge1.5$ |
|---|---:|---:|---:|
| 10–11 | .600 | .845 | .890 |
| 11–12 | .600 | .820 | .865 |
| 12–12.5 | .600 | .800 | .846 |
| 12.5–13 | .600 | .800 | .837 |
| 13–14 | .600 | .800 | .832 |
| 14–15 | .600 | .780 | .823 |
| 15–16 | .600 | .780 | .816 |
| 16–17 | .600 | .780 | .811 |
| 17–18 | .600 | .780 | .806 |
| 18–20 | .600 | .780 | .803 |
| 20–22 | .600 | .780 | .799 |
| 22–25 | .600 | .780 | .796 |
| 25–30 | .600 | .780 | .794 |
| ≥30 | .600 | .780 | .793 |

For a row $[a,b]$ and band with endpoints $(L,H)$ from $(.5,1),(1,1.5),(1.5,1.585)$ set $I=2^a$ and $n=H+[1.6+(a+1)/2+6]/I$. Then $N/i\le n$, because $\ell<2i$ and $(\log_2 i+17)/i$ decreases. Each of the 42 cases is bounded by

$$
C(LI)L^{-3/4}\max_{a\le x\le b}2^{B(x)-B(x-\lambda)-.75x}
+2^{B(a)}\exp(-2I(q-n/2)^2/n)<.834.
\tag{10}
$$

The maximum uses the finite endpoints and $10+\lambda$ when in the interval. Below that breakpoint the exponent is convex, above it linear, and on the infinite row $.33\lambda<.75$. The tail decreases since $2I(q-n/2)^2/n>.33a$ in each case and $\log_2 i/i$ decreases. The [numerical script](Collatz-optimized-check.py) evaluates (10) with $\pi$ enlarged to $22/7$. These comparisons close the induction.

## 2. A squared error estimate for inverse mass

Let $t\ge T=2^{26}$. Use

$$
u=t+1,\quad x=\log_2 u,\quad d=\lfloor.17t\rfloor,\quad y=\log_2 d,\quad
m=t-d,\quad n=\lfloor.018t\rfloor,\quad p=m+1-n.
$$

Call a word good if every nonempty suffix of length $v$ and weight $S_v$ satisfies both tests

$$
S_v\le.56v+1,\qquad |S_v-v/2|\le g(v)=16\sqrt{v\log_2(v+1)}.
\tag{11}
$$

For terminal $Y>0$ denote the legal mass of fully good length-$m$ words by $A_m(Y)$. Define $V_t(Y)$ by requiring the last $m$ bits to be good and the total weight to be at most $t/2+g(t)$. Use the same definition with $d=\lfloor.17t\rfloor$ at other lengths. Then $A_t\le V_t\le M_t$.

### Packing the tested suffix

For a good word of length $v$, the normalized offset is at most $3/(2-3^{.56})<21$ by summing the contributions of bits with $j$ trailing bits, each at most $3^{.56j+1}/2^{j+1}$. Fix $v=m$ or $p$. At fixed weight $l$, legal good words with starting points in one class modulo $3^j$ give distinct offsets congruent modulo $3^{l+j}$. When $l+j\le.51u$, the mass per class is at most

$$
(21\cdot2^v/3^{l+j}+1)3^l2^{-v}\le22/3^j.
$$

Indeed $v\ge.812u$, $.51<.63\cdot.812$ and $3^{.63}<2$. There are at most $2g(v)+1$ weights, with $v\le.831u$. Summing gives a cap $C_t/3^j$, where

$$
C_t=700\sqrt{ux}.
\tag{12}
$$

In particular each fixed prefix of length $b'$ and weight $j$ attached to a tested suffix costs at most $C_t2^{-b'}$ when we use just the compatible suffix weights. The prefix selects one class of suffix starts. The total cut guarantees $l+j\le.51u$ since $g(u)/u<.01$.

### Free extension and discarded words

First change the free length from $d$ to $d+1$, keeping the tested suffix length $m$ fixed and updating the total cut. Split each old free word into lengths $a=\lfloor d/5\rfloor$ and $b=d-a$, of weights $i,j$. Retain

$$
|i-a/2|\le\sqrt{ay},\qquad |j-b/2|\le\sqrt{by}.
$$

Since $d\ge2^{23}$, $y/d\le23/2^{23}$ and $.1699u\le d\le.17u$, these imply

$$
i\ge u/60,\quad w+1=i+j+1\le.503d,\quad 3^{w+1}\le2^b,\quad
\#\{i\}\le.37\sqrt{uy}.
\tag{13}
$$

Here $\sqrt a+\sqrt b\le1.35\sqrt d$ and $.503\log_2 3<.8$. All old central words and both extensions by a bit on the left satisfy the total cut for every good suffix, since

$$
g(t)-g(m)\ge8d\sqrt{x/t}>1.3\sqrt{tx}>\sqrt{ay}+\sqrt{by}+1.
$$

For the second segment further require $R_v=3^{S_v}/2^v\le d^3$ for all its suffixes of length $v\le b$. Under fair bits read backward, $R_v$ is a mean-one nonnegative martingale. Stopping at the first crossing or $b$ bounds the discarded fraction by $d^{-3}$. Together with the two central cuts the removed fraction is at most $4e^{-2y}+d^{-3}$. Apply (12) to the discarded old words and their extensions separately. Their total contribution to the change in mass is at most $C_t(8e^{-2y}+2d^{-3})$.

### Energy of the second segment

Let $P_{ij}$ count the retained second words of weight $j$ by $2^a o$ modulo $Q=3^{w+1}$, and $E_{ij}^2=Q\sum_z P_{ij}(z)^2$. In each residue class the offsets are distinct multiples of $Q$ apart because $2^a$ is a unit. Thus a fiber of size $c$ has offset sum at least $Qc(c-1)/2$. For the retained set $\mathcal R_j$,

$$
E_{ij}^2\le Q\#\mathcal R_j+2\sum_{\eta\in\mathcal R_j}o(\eta).
$$

To sum this over $j$, let $\tau$ be the first $v$ where $R_v>d^3$. For a fair length-$b$ word, the bit immediately before $v$ trailing bits contributes that bit times $R_v/2$ to the normalized offset. Drop the retention conditions after time $v$ to upper bound its retained expectation by $\mathbb E[R_v\,1_{\tau>v}]/4$. Multiplying fair probability by $R_v$ gives exactly the independent Bernoulli law of parameter $3/4$ on these $v$ bits. Consequently

$$
\mathbb E[2^{-b}o\,1_{\tau>b}]
\le\tfrac14\mathbb E_{3/4}\min(\tau,b)
\le \frac{3y+.585}{4\gamma},\qquad \gamma=\tfrac34\log_2 3-1>.188 .
$$

Indeed the stopped $\log_2 R$ has mean $\gamma\mathbb E_{3/4}\min(\tau,b)$ by summing the increments before stopping. Its value is at most $3y+.585$ including overshoot. With (13) this proves, for each fixed central $i$,

$$
\sum_{j\ {\rm central}} E_{ij}^2
\le \left(1+\frac{3y+.585}{2\gamma}\right)4^b\le9y\,4^b.
\tag{14}
$$

### Keeping signs across different weights

For a retained pair $i,j$ let $f$ be the histogram of full free offsets modulo $Q$. At suffix start $z$ let $v=2^dz+3^w$. The extended mass minus old mass for these words is

$$
H_{ij}(z)=\frac{3^w}{2^{d+1}}\left[2 f(v)-f(v+3^w)-f(v+2\cdot3^w)\right].
\tag{15}
$$

The even extension contributes half the old mass. An odd extension requires $2^{d+1}z\equiv2o+3^w\bmod Q$, so the old offset must be $v$ modulo $Q$. This gives (15).

Use the unnormalized Fourier transform and normalized uniform $L^2$ norm. The multiplier inside brackets is 3 on unit frequencies and zero on multiples of 3. By concatenation $f$ is the convolution of $P_{ij}$ with the first-segment histogram scaled by $3^j$. The latter has transform bounded by $2^aU(i)$ on units by (3). Parseval gives $\sum_\xi|\widehat P_{ij}(\xi)|^2=E_{ij}^2$. The affine change in (15) permutes residues, so

$$
\|H_{ij}\|_2\le \frac{3^w}{2^{d+1}}\frac{3\cdot2^aU(i)E_{ij}}{Q}
=\frac{U(i)E_{ij}}{2\cdot2^b}.
$$

For fixed $i$ the distinct $j$ terms are orthogonal on a common ternary modulus because their frequencies have distinct exact orders $3^{i+j+1}$. Take the square sum in $j$, then the triangle inequality in $i$. Use (12) at the largest of these orders, which is permitted for every tested suffix weight by the central cut with one extra bit. More explicitly $l+w+1\le t/2+g(t)$ by the full unit of slack above. The suffix measure has density at most $C_t$ relative to uniform and total mass $A_m$. Cauchy–Schwarz bounds the change from retained words by $\sqrt{C_tA_m}\|\sum_{i,j}H_{ij}\|_2$.

Since $B(x-\log_2 60)\ge55+6.6(x-26)$ by value and slope at 26, (13)–(14) show this is at most $e_t\sqrt{A_m}$ with

$$
e_t=15u^{3/4}x^{1/4}y\,2^{-55}(u/T)^{-6.6}.
\tag{16}
$$

The constant uses $.185\cdot3\sqrt{700}<15$. This is where keeping the signs saves a factor compared with adding separate absolute errors for each weight.

## 3. Uniform persistence from depth 67,108,864

If the free length remains $d$ at $t+1$, one more bit must now pass (11). A lost word has a good last $p=m+1-n$ bits. To fail the linear test the preceding $n$ bits must have more than $.56n$ ones. To fail the curved test their deviation must exceed

$$
g(m+1)-g(p)\ge8n\sqrt{\log_2(m+2)/(m+1)}.
$$

The two tails together cost at most $e^{-.0072n}+2e^{-2.6x}\le3e^{-2.6x}$. Indeed $n\ge.0179u$, $m+1\le.831u$ and $\log_2(m+2)\ge x-.3$, so $128n\log_2(m+2)/(m+1)\ge2.6x$. Apply (12) to each fixed prefix of length $d+n$. If the free length increases there is no extra test. In either case

$$
|V_{t+1}(Y)-V_t(Y)|\le e_t\sqrt{A_m(Y)}+b_t,\qquad
b_t=C_t(8e^{-2y}+2d^{-3}+3e^{-2.6x}).
\tag{17}
$$

With $s=u/T$, $x^{1.25}\le64s^{.1}$ and $x^{.5}\le\sqrt{26}s^{.05}$ by differentiation. Since $y\ge x-3$, $b_t$ is at most $700\sqrt{26T}(8e^{-46}+2\cdot2^{-69}+3e^{-67.6})s^{-2.3}$. Integrate the decreasing powers from $u=T$ to obtain

$$
\sum_{t\ge T}e_t\le\frac{15\cdot64\cdot2^{-55}T^{7/4}}{4.75}<.28,\qquad
\sum_{t\ge T}b_t<.005.
\tag{18}
$$

### Selecting classes for all future depths

Let $h=35{,}000{,}000$ and average over positive representatives of all residues modulo $3^h$. Since $T/2+g(T)<34{,}223{,}000$, the functions $V_T$ and $A_v$ for $v\le T$ depend only on this residue. Each admitted word of length $v$ and weight $l$ contributes exactly $2^{-v}$ on average, because legality selects one residue modulo $3^l$. In particular $\mathbb E A_v\le1$.

Write $H=\mathbb E V_T$. A full good word passes all tests defining $V_T$. For a fair word read backward $\exp(.48(S_v-.56v))$ is a nonnegative supermartingale by $\cosh(.24)\le\exp(.24^2/2)$. Stopping at first failure of the linear bound or time $T$ gives failure probability at most $e^{-.48}$. Failure of the curved bound costs at most $2\sum_{v\ge1}\exp(-512\log_2(v+1))<.001$ by the two-sided tail and an integral comparison. Hence $.38<H\le1$.

Using $m=m(t)$ define the following function of the initial residue alone.

$$
Z=.005+\sum_{t\ge T,\ m\le T}e_t\sqrt{A_m}
+\sum_{t\ge T,\ m>T}e_t\sqrt{2V_T}.
$$

Jensen and (18) imply $\mathbb E(V_T-Z)\ge H-.005-.28\max(1,\sqrt{2H})>1/16$, since the right side increases for $.38\le H\le1$. Put $P(a_0)=\max(V_T(a_0)-Z(a_0),0)$ for each residue. For any class with $P(a_0)>0$ and every positive representative, induction in $q$ yields $|V_q-V_T|\le Z$ for all $q\ge T$. Indeed, to sum (17) up to $q-1$, each $m>T$ encountered is smaller than $q$ and satisfies $A_m\le V_m\le V_T+Z<2V_T$. The terms with $m\le T$ are already in $Z$. On classes with $P(a_0)=0$ nonnegativity suffices. Thus

$$
M_q(Y)\ge P(Y\bmod3^h)\quad(q\ge2^{26},\ Y>0),
\qquad 3^{-h}\sum_{a_0\bmod3^h}P(a_0)>1/16.
\tag{19}
$$

## 4. An elementary moment bound

In particular at least one class has persistent mass above $1/16$. We will count paths from every class with a single common length. We will need cancellation for averages of $e_{3^D}(c4^x)$ over $3^E$ terms, where $E=2^{21}$. The following loose constants make the polynomial argument explicit.

For integers $1\le r\le24$, $K=r(r+1)/2$ and $1\le X\le3^E$, let $J_{s,r}(X)$ count pairs of ordered $s$-tuples in $[1,X]$ with equal sums of like powers for each degree 1 through $r$. I use

$$
J_{12r^2,r}(X)\le3^{280000}X^{24r^2-K}.
\tag{20}
$$

Here is a proof with constants. For fixed $r$ write $f(\alpha)=\sum_{x=1}^X e(\sum_{j=1}^r\alpha_jx^j)$ on the unit $r$-torus. Character orthogonality gives $J_{s,r}=\int|f|^{2s}$, hence an inhomogeneous system with prescribed differences has at most this many solutions. For $r=1$ fix all but one variable. For $r\ge2$ start at $s=12r^2$ and perform at most $10r$ reductions, each subtracting $r$ from $s$. Thus $s\ge2r^2$ at all times.

### A prime separating the selected coordinates

If $\log_3 X\le768$ stop. The trivial bound $X^{2s}$ costs at most $3^{768K}$ relative to $X^{2s-K}$. Otherwise let $Y=X^{1/r}>3^{32}$. Choose $4r^3$ distinct primes $Y/3^{20}<p\le Y$. To see there are enough, set $m=\lfloor Y/2\rfloor$. Then

$$
2^{2m}/(2m+1)\le\binom{2m}{m}\le(2m)^{\pi(2m)}.
$$

Each prime contributes at most $2m$ by the floor formula for factorial valuations. Thus $\pi(Y)\ge Y/(3\log_2 Y)$ on this range. Subtract $Y/3^{20}$ and use $\log_2Y\le2E$ and $Y>3^{32}$. In particular each chosen prime exceeds $r$ and $p>Y^{3/8}$.

Select the first $r$ coordinates on each side. Solutions with any specified repeated pair on one side contribute at most $XJ_{s,r}^{1-1/s}$ by bounding the repeated factor $f(2\alpha)$ by $X$ and applying Hölder to the remaining $2s-2$ factors. If repetitions on either side account for at least half the total, then $J_{s,r}\le(2r^2 X)^s\le X^{2s-K}$ since $s\ge2r^2$ and $X>3^{768}$.

Otherwise for each remaining solution the product of the pairwise differences within both selections is nonzero and of absolute value at most $X^{r(r-1)}$. It cannot be divisible by all $4r^3$ primes, since their product exceeds $X^{(3/2)r^2}$. Some prime therefore separates the first $r$ entries on both sides modulo $p$ for at least $J_{s,r}/(8r^3)$ solutions.

### Reducing the length

For that prime let $F_p$ be the sum over ordered $r$-tuples with distinct residues, using the product of their phases in $f$. The separated count equals $\int |F_p|^2|f|^{2(s-r)}$. Splitting $f$ into its $p$ residue sums and using the power mean bounds the count by $p^{2(s-r)}$ times the largest integral with the remaining variables all in one class $\xi$. Translate all variables by $-\xi$, which preserves the equalities by the binomial theorem.

Fix the selected left tuple in at most $X^r$ ways. The selected right power sums must equal the corresponding left sums modulo $p^j$ for each degree $j$, because all other variables are multiples of $p$. Lifting those target sums to residues modulo $p^r$ costs at most $p^{r(r-1)/2}$. For each lift there are at most $r!$ selected right tuples modulo $p^r$. Indeed Newton identities determine their unordered entries modulo $p$ because $p>r$. For each ordering, at each subsequent digit the linear system has determinant equal up to sign to $r!$ times the Vandermonde product of distinct entries, a unit modulo $p$. Each lift is thus unique when it exists. Representatives cost at most $(2X/p^r)^r$ since $p^r\le X$.

After fixing the selected tuples and dividing the others by $p$, the remaining inhomogeneous count is at most $J_{s-r,r}(X')$, $X'=\lceil X/p\rceil$. One may translate their common interval to start at 1, replacing prescribed differences by the resulting fixed linear combinations. We obtain

$$
J_{s,r}(X)\le
8r^3p^{2(s-r)}X^rp^{r(r-1)/2}r!(2X/p^r)^r J_{s-r,r}(X').
$$

For $R_s(X)=J_{s,r}(X)/X^{2s-K}$ all powers of $p$ cancel since $K+r(r-1)/2=r^2$. Rounding costs at most $(1+p/X)^{2s}\le3$ because $X/p\ge Y^{r-1}$. Thus $R_s(X)\le3^{200}R_{s-r}(X')$, using $24r^3 2^r r!<3^{200}$.

Each step gives $\log_3 X'\le(1-1/r)\log_3 X+21$. After $10r$ steps this is at most $21r+Ee^{-10}<768$. Hence the total exponent lost is at most $768\cdot300+240\cdot200=278400<280000$. This proves (20).

## 5. Shorter windows via polynomial sums

Let $k=2^{21}$, $L=3^E$, $h=35{,}000{,}000$ as above. I claim

$$
\left|\frac1L\sum_{x=0}^{L-1}e_{3^D}(c4^x)\right|\le3^{-18}
\quad(3\nmid c,\ 2\le D\le h+k).
\tag{21}
$$

For $D\le E+1$ the mean vanishes. The powers traverse the full coset of residues congruent to 1 modulo 3 in complete periods, since $\nu_3(4^j-1)=1+\nu_3(j)$ by repeated cubing and factoring out the part of $j$ prime to 3.

### Polynomial reduction

For $D>E+1$ put

$$
d=\left\lceil\frac{4D-E}{3E}\right\rceil,\quad
a=\left\lfloor\frac{D-E/4}{d}\right\rfloor,\quad
v=D-ad,\quad r=d-1,\quad s=12r^2,\quad K=r(r+1)/2.
$$

Then $2\le d\le24$, $E/4\le v<E/4+d$ and $3E/8-1<a\le3E/4$. The lower bound follows from $D-E/4>3E(d-1)/4$. In particular $a>v$. Split the exponent $x$ into classes $x=x_0+3^{a-1}n$. Each class has length $N=3^{E-a+1}$. With $A=4^{3^{a-1}}-1$ we have $\nu_3(A)=a$. In $(1+A)^n$ the terms above degree $d$ vanish modulo $3^D$, since $(d+1)a>D$.

The character on each class equals $e(P(n))$ for a degree-$d$ polynomial. For term $j$ use $c4^{x_0}A^j\binom nj$ modulo $3^D$, cancelling the power of 3 in $j!$ against $A^j$ and inverting its unit part modulo $3^D$ before dividing the polynomial by $3^D$. Thus if $\alpha$ is its leading coefficient, $d\alpha$ has exact denominator

$$
q=3^{v+\nu_3((d-1)!)},\qquad 3^{E/4}\le q\le 3^{E/4+50}.
\tag{22}
$$

### Moment of the shifted mean

Set $Z=N/3^{21}$. Replacing the mean on $0\le n<N$ by $B$, the average of $e(P(n+z))$ over those $n$ and $1\le z\le Z$, changes it by at most $2/3^{21}$. Jensen gives

$$
|B|^{2s}\le\frac{1}{NZ^{2s}}\sum_{n<N}\left|\sum_{z=1}^Z e(P(n+z))\right|^{2s}.
$$

Expand the $s$-th power inside the square and group its tuples by sums of the first $r-1$ powers of the shifts. There are at most $s^{r-1}Z^{K-r}$ groups, so Cauchy–Schwarz costs that factor. Within each group the phases from powers below $r$ are common. The coefficient of $z^r$ is $d\alpha n+\beta$ with constant $\beta$, and that of $z^d$ is independent of $n$. Thus after removing the common phase, the group sum is $\sum_b C_b e(d\alpha n b)$ where $b$ denotes the sum of the $r$-th powers and $|C_b|$ is at most the corresponding tuple count.

Complete the nonnegative square over $n$ to whole periods of length $q$, costing at most $1+q/N$ in the average. Orthogonality groups the $b$'s by residue modulo $q$. Each residue has at most $1+sZ^r/q$ possible values. Cauchy–Schwarz then reduces to the sum of the squared exact counts over groups and $b$, precisely $J_{s,r}(Z)$. By (20),

$$
\begin{aligned}
|B|^{2s}
&\le s^{r-1}Z^{-r}(1+q/N)(1+sZ^r/q)\,3^{280000}\\
&\le3^{280000+300-E/4}.
\end{aligned}
\tag{23}
$$

For the second line $N\ge3^{E/4+1}$, $Z^r\ge3^{E/4-20}$, $1+q/N\le3^{50}$ and $Z^{-r}+s/q\le(3^{20}+s)3^{-E/4}$. The factor $s^{r-1}3^{50}(3^{20}+s)$ is less than $3^{300}$ for $s\le6348$ and $r\le23$. Since $2s\le12696$ and $E/4-280300=243988>19\cdot12696$, the resulting $|B|$ is below $3^{-19}$. Adding the shift error proves (21).

## 6. Counting all matches and projecting to density

Set $D_*=2kL$. Independently choose $x_j$ uniformly from $0,\ldots,L-1$ for $0\le j<k$. Set $\epsilon_0=0$ and take independent fair bits $\epsilon_j$ for $1\le j<k$. Put one odd bit in each window at zero-based position $2[L(k-1-j)+x_j]+\epsilon_j$, leaving the other bits zero. There are exactly $j$ ones to its right. The condition for reaching 4 from a start in $a_0\bmod3^h$ is

$$
F=\sum_{j<k}3^j2^{\epsilon_j}4^{L(k-1-j)+x_j}+3^ka_0-4^{kL+1}
\equiv0\pmod{3^{h+k}}.
\tag{24}
$$

Fix the $\epsilon_j$ for the moment. The extra factors $2^{\epsilon_j}$ are units modulo 3. Fourier inversion writes $3^{h+k}\Pr(F\equiv0)$ as a sum of mean characters. The constant and both order-three characters each contribute one, since $F\equiv0\bmod3$ identically. For order $3^D$ with $2\le D\le E+k$, the window $j=\max(0,D-E-1)$ has reduced exponent between 2 and $E+1$, so its mean vanishes. For higher orders every window has reduced exponent at least 2, and (21) bounds their joint mean by $3^{-18k}$ by independence. Their total absolute contribution is at most $3^{h+k-18k}=3^{-651584}<1$.

For each class $a_0$ and each fixed parity choice there are more than $2\cdot3^{Ek-h-k}$ matches. Different choices give distinct words, so over all $2^{k-1}$ choices there are more than $2^k3^{Ek-h-k}$ matches per class. Each is legal at terminal 4, with positive starting integer $Y=(4^{kL+1}-o(w))/3^k$ in the required class. For each match prepend every legal word of length $q$ at its $Y$. The concatenations are distinct, since their last $D_*$ bits recover the match and their first $q$ bits recover the prefix. Each start determines a unique word at the common depth, so there is no double counting. From (19),

$$
W_{q+D_*}>
2^k3^{Ek-h-k}\frac{3^k}{2^{D_*}}\sum_{a_0\bmod3^h}P(a_0)
>\frac{2^k3^{Ek}}{16\cdot2^{D_*}}\qquad(q\ge2^{26}).
$$

Apply (2) to get (1). Here $Ek=2^{42}$ and $2^k3^{Ek}>64\mu$.

**Scope of the result.** The calculations propose a quantitative improvement to a lower bound. The [existing Lean work](Positive-natural-density.md) supplies the qualitative context. The new Fourier estimate, the simultaneous control of all later masses and the polynomial window estimate have no new Lean verification here. The numerical checker covers scalar inequalities and small finite identities only. Nothing here establishes $\delta=1$ or a uniform time to reach 1.

[Previous proof](Collatz-r7-paper.md) · [Check the numbers](Collatz-optimized-check.py) · [Density and first passage](Delta-one-assembly.md)
