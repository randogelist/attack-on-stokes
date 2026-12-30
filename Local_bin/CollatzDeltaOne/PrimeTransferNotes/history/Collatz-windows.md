# Shorter paths for the Collatz density lower bound

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · Proposed derivation with a finite calculation · Awaiting Lean verification**

Let $\delta$ be the natural density of positive integers that eventually reach 1 under the ordinary Collatz map. My improved candidate is

$$
\boxed{\displaystyle
\delta\ \ge\ \frac{2^{179000}\,3^{26850000000}}{64\mu\,2^{D_*}}
\ >\ 2^{-D_*},\qquad D_*=358000\cdot3^{150000},
\quad\mu=\tfrac12\log(4/3).}
\tag{1}
$$

The main changes are a finite estimate for cancellation in parity words and counting paths with the actual weights of the useful residue classes. The [companion program](Collatz-windows-check.py) verifies the finite inequalities and tests small examples. It does not check the analytic proof.

| Quantity | [Previous estimate](Collatz-optimized.md) | This calculation |
|---|---:|---:|
| Depth $T$ from which mass persists | 67,108,864 | 3,000,000 |
| Ternary digits $h$ | 35,000,000 | 1,546,000 |
| Window exponent $E$ | 2,097,152 | 150,000 |
| Number $k$ of windows | 2,097,152 | 179,000 |
| Added path length $D_*$ | $2^{22}3^{2097152}$ | $358000\cdot3^{150000}$ |

The new bound is still extremely small. The work concerns a lower bound for $\delta$, leaving its value and the density-one question open. See the [earlier Lean review](Positive-natural-density.md) for what had already passed.

## 1. The inverse weights and a new Fourier envelope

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

Use $e(x)=\exp(2\pi\mathrm i x)$ and $e_D(a)=e(a/D)$. For $3\nmid z$, put $D=3^{i+1}$ and

$$
F(t,i,z)=2^{-t}\left|\sum_{\operatorname{len}(w)=t,\ |w|_1=i} e_D(z\,o(w))\right|.
$$

I will use the envelope

$$
F(t,i,z)\le U(i)=\min\left\{(3i+1)^{-1/2},\frac{5\cdot2^{24}}{i^4},\frac{2^{49}}{i^6}\right\},
\qquad U(0)=1.
\tag{3}
$$

This power bound is designed for the range needed below. The earlier quadratic exponent in $\log_2 i$ is stronger for sufficiently large $i$.

Induct on $t$. Write $p_n(j)=2^{-n}\binom nj$ with zero values off its support. The maximum over $n$ at fixed $i\ge1$ occurs at $2i-1,2i$ and is at most $(3i+1)^{-1/2}$ by the consecutive central binomial ratios. The first branch of (3) therefore holds, and suffices through $i=214$. For $i\ge215$ and $t<1.7i$ the binomial tail is at most $e^{-.026i}\le U(i)$. For the comparison check $i=215$ for the first two branches and $i=500$ for the third, using $4/i<.026$ from 215, $6/i<.026$ from 500 and the fact the third branch is inactive below 500. We use $\Pr(S_n-n/2\ge v)\le e^{-2v^2/n}$ for fair bits, by the exponential moment and $\cosh(x/2)\le e^{x^2/8}$.

### Removing a block

Assume $t\ge1.7i$. Let $Z$ be the centered representative of $z2^t\bmod D$, and let $\ell=\nu_2(Z)$. This is finite since $3\nmid z$. In particular $\ell\le(i+1)\log_2 3-1$. For a suffix $w$ of length $N$ and weight $s$ its phase in the split coefficient is

$$
e_D(Z\,2^{-N}o(w)),
$$

with the inverse of 2 taken modulo $D$. The remaining coefficient has length $t-N$, weight $i-s$ and denominator $3^{i-s+1}$. It depends on $s$ alone for fixed $N$. Terms with $s>i$ are zero. Thus one may sum suffix phases at fixed weight **before** taking absolute values. The normalized sum of those absolute values over weights will be called $G$. A restriction on the total removed weight can only lower this sum. For the excluded weights we may instead use their original binomial probabilities.

Let $G_s$ denote each nonnegative contribution to $G$. Then $G_s\le p_N(s)$ and the induction bound is $\sum_s G_sU(\max(i-s,0))$. This also works for $s=0$ since the residual length decreased.

For $\ell=0$ remove two bits. If $b$ represents $Z/4$ centered modulo $D$, then $4b-Z$ is a nonzero multiple of $D$ since $Z$ is odd. Hence $|b|\ge D/8$. The two mixed words give $G\le(1+\cos(\pi/8))/2<.962$. We have $.962(i/(i-2))^4<1$ for $215\le i<500$, and $.962(i/(i-2))^6<1$ from 500. This handles that case.

For $\ell\ge1$, choose integers $r,m,g$ with $r+m=\ell$ and remove $N=\ell+g$ bits. Split the removed word as $AR$, with $R$ the last $r$ bits. Since $Z=2^\ell s_0$ with $s_0$ odd, the exact phase is

$$
e\!\left(\frac{Z\,o(AR)}{D2^N}\right)
e_{2^g}\!\left(-s_0D^{-1}o(AR)\right).
\tag{4}
$$

The second inverse is modulo $2^g$. To check the identity, choose an integer $k$ with $s_0+kD\equiv0\bmod 2^g$ and write the exponent as $(s_0+kD)o(AR)/(D2^g)$.

Freeze $R$ and replace the first factor by $e(Z\,o(R)/(D2^r))$. The average absolute error is at most

$$
\sqrt{2\pi}\,\sqrt{(m+g)/4}\,\rho^r,\qquad
\rho=\frac{1+\sqrt3}{2\sqrt2}<0.966.
\tag{5}
$$

Indeed $|e(u)-1|\le2\sqrt{\pi|u|}$, $|Z|/D\le1/2$, and the discarded part of the normalized offset is $3^{|R|_1}2^{-r}o(A)2^{-(m+g)}$. Independence and $\mathbb E[o(A)2^{-(m+g)}]=(m+g)/4$ give (5) by Cauchy–Schwarz. The mean follows at once from the offset recurrence for a fair bit. Taking absolute values after grouping by weight increases the bound by at most this mean error. No independence of bits along an actual long orbit is used.

We always use $g=1$ or 20, so $N\le1.585(i+1)-1+20<1.7i$. For $g=1$ the ideal sign is determined by the first bit of $A$ alone. The absolute sum at fixed weights is then $\max p_m\le1/\sqrt{1.5m}$ for $m\ge1$. For small $m$ use the exact central atom. A second bound on the error (5) follows by conditioning on the last $r$ bits. Concavity of $x\mapsto\min(2,x)$ and the mean of the earlier normalized offset give

$$
\sum_{b=0}^r p_r(b)\min(2,.786(m+g)3^b/2^r).
\tag{6}
$$

For $m=g=1$ one can directly pair the mixed words. Their absolute multiplier is $|\sin(\pi Z3^{|R|_1}/(D2^{\ell+1}))|$. Take either the linear bound or the square root of the linear bound on this sine. This gives
$G\le\min(.697,.5+.314(.966)^{\ell-1})$. For $g=20$ the estimate below is much stronger.

## 2. A finite bound for twenty bits

Factor $A$ as a length-$g$ word $v b$ followed by $m$ bits, with $b$ a single bit. Fix the total weight $K$ of $A$. Put $x_v=3^{-|v|_1}o(v)\bmod 2^g$. The second phase in (4) depends on $v b$ through $3^{-|vb|_1}o(v b)\equiv x_v+2^{g-1}b\bmod2^g$. Everything else in that phase is the odd factor $a3^K$ where $a=-s_0D^{-1}3^{|R|_1}$. The normalized contribution at weight $K$ therefore equals, up to a common unit complex factor,

$$
2^{-g}\sum_{\operatorname{len}(v)=g-1}
 e_{2^g}(a3^Kx_v)\,\Delta p_m(K-|v|_1),
\qquad \Delta p(j)=p(j)-p(j-1).
\tag{7}
$$

Write $A_{K,j}$ for the sum of the phases in (7) over $|v|_1=j$, including the multiplier $2^{-g}$. Put $A_K=\sum_j A_{K,j}$ and $B_K=\sum_j |j-10||A_{K,j}|$. The crucial finite result is that every interval $I$ of consecutive integers satisfies

$$
\sum_{K\in I}|A_K|\le .177+.000563\,\# I,\qquad
\sum_{K\in I} B_K\le 1.065+.00502\,\# I.
\tag{8}
$$

### Reproducing the finite calculation

Let $A_{g,j}(k)$ denote the same restricted sum for phase frequency $k$ instead of $a3^K$. Starting with $A_{1,0}=1/2$, the recursion is

$$
A_{g,j}(k)=\tfrac12\left(A_{g-1,j}(k)+e_{2^g}(h)A_{g-1,j-1}(h)\right),
\quad h=3^{-1}k\bmod 2^g.
$$

This follows by splitting off the first bit of $v$ and using $x_{0v}=2x_v$, $x_{1v}=3^{-1}(1+2x_v)$. Negative weights give zero. Powers of 3 modulo $2^{20}$ have period $Q=2^{18}$. Their negatives give the other half of the units, since powers of 3 reduce to 1 or 3 modulo 8. Thus every odd $a$ gives a cyclic shift, possibly conjugated, of the same arrays in absolute value.

Subtract the proposed slope in each array. Its sum over a period is negative, so a maximal interval sum needs at most one period. Two consecutive periods cover all possible starting points. Updating the largest sum ending at each point by adding the next entry and taking the maximum with zero gives upper bounds .175475 and 1.063410 respectively. These are below the intercepts in (8).

The [checker](Collatz-windows-check.py) uses integers scaled by $R=2^{30}$. The root table is built by interleaving even and odd powers. Each primitive root is rounded from rational Taylor polynomials through degree 32 at $2\cdot3.141592653589793/2^g$ for $g\ge2$. The truncation and angle errors together are below $.1/R$ per coordinate by the factorial remainder and $3.141592653589793<\pi<3.141592653589794$. Each multiplication and rounding adds less than $5/R$ in complex norm, so all roots have error below $100/R$.

For the coefficient recursion the true sum of moduli over weights is at most $1/2$. If the previous sum of errors is $e$, the next is at most $(1+50/R)e+25/R+3g/R$. The last term covers coordinate flooring in the product and division by two. Starting at zero, after 19 steps it is below $1200/R$. The two scanned arrays add $1200/R$ and $12000/R$ respectively to upward-rounded moduli. Squared integer comparisons check the rounded square roots. The products and sums in this calculation fit in signed 64-bit integers, since root coordinates are at most $R+100$, and the total coefficient modulus is below $.501$. The final interval scan uses Python integers.

### From (8) to a block bound

Replace the shifts $j=|v|_1$ in (7) by 10. The common term uses $|A_K|$ against $|\Delta p_m(K-10)|$. For each change telescope $|j-10|$ differences. Together these errors are bounded by $B_K$ times the maximum of $|\Delta^2p_m|$ over shifts from 0 to 19. Write $D_1=4/(\pi(m+1))$ and $D_2=3.2/m^{3/2}$. Then

$$
\begin{aligned}
\|\Delta p_m\|_\infty&\le D_1,& \|\Delta^2p_m\|_\infty&\le D_2,\\
\|\Delta p_m\|_1&\le 2/\sqrt{1.5m},&
\|\Delta^2p_m\|_1&\le 4\sqrt2/m .
\end{aligned}
$$

For the suprema integrate the absolute Fourier transforms $2^j|\sin\pi t|^j|\cos\pi t|^m$ on $[0,1]$ for $j=1,2$. The latter integral equals $4\int_0^1|\cos\pi t|^m dt/(m+2)$ and is at most $4\sqrt{2/(\pi m)}/(m+2)$ by the Gaussian majorant for cosine on $[-\pi/2,\pi/2]$. For the first absolute sum use unimodality. For the second use Cauchy–Schwarz and

$$
\Delta^2 p_m(b)=
\frac{4[(m+2-2b)^2-(m+2)]}{(m+2)(m+1)}p_{m+2}(b).
$$

The fourth moment of $m+2$ fair signs is $3(m+2)^2-2(m+2)$.

Integrate the bound (8) over superlevel sets, taking their interval hulls. For $|\Delta p_m|$ the hull adds at most $\sqrt{m+2}+3$ sites. For $|\Delta^2 p_m|$ it adds at most $2\sqrt{m+3}+5$, plus 19 for the shifts. Indeed both tails decrease outwards beyond the extreme turning points. These points lie within one site of the extreme zeros of the next signed difference. For the first function use the displayed second difference. For the second, $\Delta^3 p_m(b)$ is $p_{m+3}(b)$ times a positive constant times $z(z^2-3(m+3)+2)$, where $z=m+3-2b$. Hence all holes are confined between the outer turning points, with the indicated rounding allowance.

Thus for $m\ge32$ the bound before the real phase error is

$$
\begin{aligned}
G_0(m)&\le .177D_1+.000563(2/\sqrt{1.5m}+(\sqrt{m+2}+3)D_1)\\
&\quad+1.065D_2+.00502(4\sqrt2/m+(2\sqrt{m+3}+24)D_2)\\
&\le .30/m+.0018/\sqrt m+4/m^{3/2}.
\end{aligned}
\tag{9}
$$

Use $\sqrt{m+j}\le\sqrt m\sqrt{1+j/32}$ for the last comparison. The actual bound is $G\le G_0(m)+\sqrt{1.572(m+20)}(.966)^r$ by (5).

## 3. Closing the induction at every weight

### Finite range through 65,536

Use integer intervals starting at $a=1$, ending at $b=\min(65536,a+\lfloor a/600\rfloor)$, then starting at the previous end plus one. For $\ell$ use the same rule with divisor 400 up to 131,072. Skip the $i$ intervals covered by the first branch alone. Only pairs of intervals $[a,b]$ and $[l,h']$ with $l\le1.585(b+1)-1$ matter.

For each $\ell$ interval, the checker chooses an upper bound $G$ at $\ell=l$ using (5), (6), (9) or the mixed-pair estimate. For larger $\ell$ in the interval use the same $m,g$ and increase $r$ by $\ell-l$. Each error bound still holds. In (6) this follows by concavity, since $3^{S_r}/2^r$ is a mean-one martingale. The mixed-pair estimate has $m=g=1$ throughout. Floating point suggestions of $m$ are re-evaluated with rational upper bounds.

Put $N_0=h'+g$. For $1\le j\le19$ set

$$
s_j=\min\left(N_0,\left\lceil N_0/2+j\sqrt{N_0}/4\right\rceil\right),
\quad R_j=\min(G,(.882497)^{j^2}),\quad R_0=G.
$$

The implementation can enlarge $s_j$ by one. The total $G_s$ above $s_j$ is at most $R_j$ since $e^{-1/8}<.882497$. The weight cost is nondecreasing in $s$. Place each allowed tail as far right as possible to obtain

$$
\sum_sG_s U(\max(i-s,0))
\le\sum_{j=1}^{19}(R_{j-1}-R_j)U(\max(a-s_j,0))+R_{19}.
\tag{10}
$$

Equivalently, sum the successive increases of the cost against the tail bounds. Rounding $G$ and the tail caps upwards preserves this inequality. The checker rounds these caps and the right-hand $U$ up on a $2^{-60}$ grid, rounding $U(b)$ down. It splits each integer product into 30-bit halves and adds two final units to cover the omitted low product and right shift. All quantities are nonnegative, the sum of the mass factors is at most one, and even with rounding the total stays below $2^{61}$ grid units. The last tail costs just one grid unit.

**Result.** In all 4,267,661 tested rectangles the upper bound divided by $U(b)$ is below .99. The largest observed ratio is .984035 to six decimal places, at $i=251$ and $\ell=51$.

### Infinite range

For $i>65536$, if $\ell<1024$ use $.697$ and deterministic cost $(1-1024/i)^{-6}$. Otherwise take $g=20$ and $r=\lceil40\log_2\ell\rceil$. Substituting $\ell-40\log_2\ell-1$ for $m$ in the denominators of (9) and $\ell+20$ for $m+20$ in (5) gives a decreasing bound, since $40\log_2(.966)<-1/2$. This gives the following cases.

| Range | Bound on $G$ | Removed weight used |
|---|---:|---:|
| $1024\le\ell<i/2$ | .00086 | $s\le.51i$ deterministically |
| $i/2\le\ell<i$ | .000021 | $s\le.60i$ |
| $i\le\ell$ | .000013 | $s\le.82i$ |

The cost through each cut $s\le qi$ is at most $G(1-q)^{-6}$ in units of $U(i)$. For the last two rows $N\le1.001i$ and $N\le1.586i$ respectively. The additional price for omitted weights is at most $i^6 2^{-49}\exp[-2i(q-n/2)^2/n]$ with the respective multiplier $n$. Each is below .001 at 65536 and decreasing thereafter. All three rows cost less than one. This proves (3) subject to the stated finite calculation.

## 4. Persistence starting at three million

Set $T=3{,}000{,}000$, $h=1{,}546{,}000$. For $t\ge T$ write

$$
u=t+1,\quad d=\lfloor.153t\rfloor,\quad y=\log_2 d,\quad
m=t-d,\quad n=\lfloor.027t\rfloor,\quad p=m+1-n.
$$

Call a word good if every suffix of length $v\ge1$ has weight $S_v$ satisfying

$$
S_v\le.56v+1,\qquad |S_v-v/2|\le.015v+100.
\tag{11}
$$

Write $A_v(Y)$ for the legal mass of fully good words of length $v$ at $Y$. Let $V_t(Y)$ require a good last $m$ bits and total weight at most $.515t+100$, with the same definition at smaller depths. Thus $A_t\le V_t\le M_t$.

### A smaller packing constant

Write $R_j=3^{S_j}/2^j$. A bit immediately before $j$ trailing bits contributes $R_{j+1}/2-R_j/4$ to the normalized offset, so for a good length-$v$ word

$$
2^{-v}o=\tfrac14\left(\sum_{j=1}^{v-1}R_j+2R_v-1\right).
$$

For $v=m,p$ this is below 5.47. Indeed $\sum_{j\ge1}3^{\lfloor.56j+1\rfloor}/2^j<22.86$ by summing a period of 25 and using the ratio $3^{14}/2^{25}$. Also $R_v<.01$. At fixed weight $l$, legal good words with starting points in one class modulo $3^j$ give distinct offsets congruent modulo $3^{l+j}$. When $l+j\le.516u$ the mass per class is at most

$$
(5.47\cdot 2^v/3^{l+j}+1)3^l2^{-v}\le5.5/3^j .
$$

Indeed $v\ge.82u$ and $1.585\cdot.516<.82$, with $3^{l+j}2^{-v}<.01$. There are at most $.03v+201$ weights by (11) and $v\le.848u$. Thus the total cap is $C_t/3^j$ where $C_t=.142u$. For any fixed prefix of length $b'$ and weight $j$ attached to that suffix, legality selects one class of suffix starts. Its combined mass is therefore at most $C_t2^{-b'}$ if only compatible weights are used. The total cut guarantees $l+j\le.516u$.

### The free block

Increase the free length from $d$ to $d+1$ while keeping the tested suffix length $m$ fixed and updating the total cut. Split each old free word into lengths $a=\lfloor.196d\rfloor$ and $b=d-a$ of weights $i,j$. Retain

$$
|i-a/2|\le\sqrt{ay},\quad |j-b/2|\le\sqrt{by},\quad
w=i+j\le d/2+\sqrt{dy}.
$$

Since $.15299u\le d\le.153u$ and $y/d$ decreases, the following estimates hold.

$$
i\ge .01454u,\qquad w+1\le.507d,\qquad
3^{w+1}\le2^b,\qquad \#\{i\}\le.348\sqrt{uy}.
\tag{12}
$$

Here $.507\log_2 3<.804$ and $.015d>\sqrt{dy}+1$. Therefore old retained words and both one-bit extensions meet the total cut for every good suffix, including a full unit of slack for the extra ternary digit.

For the second segment further require $R_v=3^{S_v}/2^v\le d^3$ for all its suffixes of length $v\le b$. Under fair bits read backward, $R_v$ is a mean-one nonnegative martingale. Stopping at the first crossing or $b$ bounds the discarded fraction by $d^{-3}$. Together with the three weight cuts the removed fraction is at most $5e^{-2y}+d^{-3}$. Apply the packing bound to the discarded old words and their extensions separately. Their total contribution to the change in mass is at most $C_t(10e^{-2y}+2d^{-3})$.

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

Indeed the stopped $\log_2 R$ has mean $\gamma\mathbb E_{3/4}\min(\tau,b)$ by summing the increments before stopping. Its value is at most $3y+.585$ including overshoot. With (12) this proves, for each fixed central $i$,

$$
\sum_{j\ {\rm central}} E_{ij}^2
\le \left(1+\frac{3y+.585}{2\gamma}\right)4^b\le9y\,4^b.
\tag{13}
$$

### Keeping signs across different weights

For a retained pair $i,j$ let $f$ be the histogram of full free offsets modulo $Q$. At suffix start $z$ let $v=2^dz+3^w$. The extended mass minus old mass for these words is

$$
H_{ij}(z)=\frac{3^w}{2^{d+1}}\left[2 f(v)-f(v+3^w)-f(v+2\cdot3^w)\right].
\tag{14}
$$

The even extension contributes half the old mass. An odd extension requires $2^{d+1}z\equiv2o+3^w\bmod Q$, so the old offset must be $v$ modulo $Q$. This gives (15).

Use the unnormalized Fourier transform and normalized uniform $L^2$ norm. The multiplier inside brackets is 3 on unit frequencies and zero on multiples of 3. By concatenation $f$ is the convolution of $P_{ij}$ with the first-segment histogram scaled by $3^j$. The latter has transform bounded by $2^aU(i)$ on units by (3). Parseval gives $\sum_\xi|\widehat P_{ij}(\xi)|^2=E_{ij}^2$. The affine change in (15) permutes residues, so

$$
\|H_{ij}\|_2\le \frac{3^w}{2^{d+1}}\frac{3\cdot2^aU(i)E_{ij}}{Q}
=\frac{U(i)E_{ij}}{2\cdot2^b}.
$$

For fixed $i$ the distinct $j$ terms are orthogonal on a common ternary modulus because their frequencies have distinct exact orders $3^{i+j+1}$. Take the square sum in $j$, then the triangle inequality in $i$. Use the packing bound at the largest of these orders, which is permitted for every tested suffix weight by the central cut with one extra bit. More explicitly $l+w+1\le t/2+(.015t+100)$ by the full unit of slack above. The suffix measure has density at most $C_t$ relative to uniform and total mass $A_m$. Cauchy–Schwarz bounds the change from retained words by $\sqrt{C_tA_m}\|\sum_{i,j}H_{ij}\|_2$.

Combining (3), (12) and (13) gives the bound $e_t\sqrt{A_m}$ with

$$
e_t=.174\,(3/2)\sqrt{.142}\,u y\,\frac{2^{49}}{(.01454u)^6}.
\tag{15}
$$

### Moving the test by one bit

If the free length remains $d$ at $t+1$, one more bit must pass (11). A lost word has a good last $p=m+1-n$ bits. To fail at length $m+1$, the preceding $n$ bits must either exceed $.56n$ in weight or deviate by more than $.015n$ from their mean. The total probability is at most $3\exp(-.00045n)$. Apply the packing bound to each fixed prefix of length $d+n$. When the free length increases this extra test is unnecessary. Hence

$$
|V_{t+1}(Y)-V_t(Y)|\le e_t\sqrt{A_m(Y)}+b_t,\quad
b_t=.142u(10e^{-2y}+2d^{-3}+3e^{-.00045n}).
$$

For $s=u/T$ use $18.80+\log_2s\le y\le18.81s^{.09}$ and $.00045n\ge36.4s$. Then $e_t$ is bounded by its expression with $u=T,y=18.81$ times $s^{-4.91}$. For the last term of $b_t$ use $e^{-36.4s}\le e^{-36.4}s^{-36.4}$. Integrating the three decreasing powers and the bound for $e_t$ from $u=T$ gives

$$
\sum_{t\ge T}e_t<.349,\qquad
\sum_{t\ge T}b_t\le .142T^2\left(
\frac{10e^{-37.6}}{.88}+\frac2{(.15299T)^3}+\frac{3e^{-36.4}}{34.4}
\right)<.001 .
\tag{16}
$$

### One function that works for every later depth

Average over positive representatives of all residues modulo $3^h$. Since $.515T+100<h$, the functions $V_T$ and $A_v$ for $v\le T$ depend only on this residue. Each admitted length-$v$ word of weight $l$ contributes exactly $2^{-v}$ on average since legality selects one residue modulo $3^l$. In particular $\mathbb E A_v\le1$.

Write $H=\mathbb E V_T$. A full good word passes all tests defining $V_T$. For a fair word read backward $\exp(.48(S_v-.56v))$ is a nonnegative supermartingale by $\cosh(.24)\le\exp(.24^2/2)$. Check the first 64 steps exactly, with $c_0(0)=1$ and
$c_v(j)=1_{25j\le14v+25}(c_{v-1}(j)+c_{v-1}(j-1))$ using zero outside the supported weights. At each surviving endpoint apply the stopped supermartingale to the remaining linear test. The resulting survival probability is at least

$$
2^{-64}\sum_j c_{64}(j)(1-\exp(.48(j-.56\cdot64-1)))>.443.
$$

The two sides of the second test together cost at most $2e^{-12}$, by the same stopping argument using exponent $.12=8\cdot.015$ for each sign. Hence $.44<H\le1$.

Using $m=m(t)$ define the following function of the initial residue alone.

$$
Z=.001+\sum_{t\ge T,\ m\le T}e_t\sqrt{A_m}
+\sum_{t\ge T,\ m>T}e_t\sqrt{2V_T}.
$$

Jensen and (16) imply $\mathbb E(V_T-Z)\ge H-.001-.349\max(1,\sqrt{2H})>1/16$, since the right side increases for $.44\le H\le1$. Put $P(a_0)=\max(V_T(a_0)-Z(a_0),0)$ for each residue. For any class with $P(a_0)>0$ and every positive representative, induction in $q$ yields $|V_q-V_T|\le Z$ for all $q\ge T$. Indeed, to sum the one-step bound up to $q-1$, each $m>T$ encountered is smaller than $q$ and satisfies $A_m\le V_m\le V_T+Z<2V_T$. The terms with $m\le T$ are already in $Z$. On classes with $P(a_0)=0$ nonnegativity suffices. Thus

$$
M_q(Y)\ge P(Y\bmod3^h)\quad(q\ge T,\ Y>0),
\qquad 3^{-h}\sum_{a_0\bmod3^h}P(a_0)>1/16.
\tag{17}
$$

## 5. Shortening the windows

We need an explicit estimate for the mean characters of shifted powers of four. Take

$$
E=150000,\quad L=3^E,\quad k=179000,\quad h=1546000,
\qquad h+k=1725000=11.5E .
$$

### A smaller loss in the polynomial moment

Write $J_{s,r}(X)$ for the number of pairs of ordered $s$-tuples in $[1,X]$ with equal sums of like powers for each degree 1 through $r$. Put $K=r(r+1)/2$. For $1\le r\le14$ and integer $1\le X\le3^{E/2}$ I use

$$
J_{1568,r}(X)\le3^{20034}X^{3136-K}.
\tag{18}
$$

For fixed $r$ write $f(\alpha)=\sum_{x=1}^X e(\sum_{j=1}^r\alpha_jx^j)$ on the unit $r$-torus. Character orthogonality gives $J_{s,r}=\int |f|^{2s}$, hence an inhomogeneous system with prescribed differences has at most this many solutions. For $r=1$ fix all but one variable. For $r\ge2$ start at $s=1568=8\cdot14^2$. A reduction subtracts $r$ from $s$.

While $u=(\log_3 X)/r>12$ choose $2r^3$ primes in $(Y^\theta,Y]$, where $Y=3^u$ and $\theta=.75$ for $u\le64$, $.9$ otherwise. To justify the supply, let $m=\lfloor Y/2\rfloor$. The bounds $2^{2m}/(2m+1)\le\binom{2m}{m}\le(2m)^{\pi(2m)}$ follow by summing the binomial row and by bounding each prime contribution using the factorial valuation formula. Hence $\pi(Y)\ge.99Y/\log_2Y$ on this range. Subtract $1+Y^\theta/2$ for the smaller primes. The difference exceeds 17,000 at $u=12$ and at the start of the second range, and increases on both ranges by differentiation.

Select the first $r$ entries on each side. Solutions with any specified repeated pair on one side contribute at most $J_{s,r}^{1-1/(2s)}$, by Hölder on $|f(2\alpha)||f(\alpha)|^{2s-2}$ and invariance of the integral under doubling. Since $J_{s,r}\ge X^s$, the fraction with any such repetition on either side is at most $r^2/\sqrt X<.01$. For a remaining pair the product of all differences within both selections is nonzero and of absolute value at most $X^{r(r-1)}$. At most $r^2(r-1)/\theta<4r^3/3$ selected primes can divide it. Averaging thus gives one prime separating both selections modulo $p$ on at least a quarter of all solutions.

### Reducing the length

For that prime let $F_p$ be the sum over ordered $r$-tuples with distinct residues, using the product of their phases in $f$. The separated count equals $\int |F_p|^2|f|^{2(s-r)}$. Splitting $f$ into its $p$ residue sums and using the power mean bounds the count by $p^{2(s-r)}$ times the largest integral with the remaining variables all in one class $\xi$. Translate all variables by $-\xi$, which preserves the equalities by the binomial theorem.

Fix the selected left tuple in at most $X^r$ ways. The selected right power sums must equal the corresponding left sums modulo $p^j$ for each degree $j$, because all other variables are multiples of $p$. Lifting those target sums to residues modulo $p^r$ costs at most $p^{r(r-1)/2}$. For each lift there are at most $r!$ selected right tuples modulo $p^r$. Indeed Newton identities determine their unordered entries modulo $p$ because $p>r$. For each ordering, at each subsequent digit the linear system has determinant equal up to sign to $r!$ times the Vandermonde product of distinct entries, a unit modulo $p$. Each lift is thus unique when it exists. Representatives cost at most $(2X/p^r)^r$ since $p^r\le X$.

After fixing the selected tuples and dividing the others by $p$, the remaining inhomogeneous count is at most $J_{s-r,r}(X')$, $X'=\lceil X/p\rceil$. One may translate their common interval to start at 1, replacing prescribed differences by the resulting fixed linear combinations. We obtain

$$
J_{s,r}(X)\le
4p^{2(s-r)}X^rp^{r(r-1)/2}r!(2X/p^r)^r J_{s-r,r}(X').
$$

For $R_s(X)=J_{s,r}(X)/X^{2s-K}$ all powers of $p$ cancel since $K+r(r-1)/2=r^2$. Rounding costs at most $(1+p/X)^{2s}\le2$ since $X/p\ge Y^{r-1}$. Thus $R_s(X)\le8r!2^r R_{s-r}(X')\le3^{3r}R_{s-r}(X')$ for these $r$.

The next $u$ is at most $u(1-(\theta-.001)/r)$, including the ceiling since $\log_3(1+p/X)\le .001u$. Initially $u\le75000/r\le126000/r$. The number of steps to $u\le12$ is at most

$$
r\left(\frac{\log(126000/(64r))}{.899}
+\frac{\log(64/12)}{.749}\right)+2\le111 .
$$

The expression increases through $r=14$, leaving at least $r$ variables per side. At the terminal scale fix all but $r$ right-hand coordinates and apply Newton identities over the rationals. Then $J_{s',r}(X')\le r!(X')^{2s'-r}$, costing an exponent at most $12r(K-r)+3r$ in base 3. Adding at most $112\cdot3r$ from the reductions gives at most $20034$ at $r=14$. This proves (18).

### A uniform mean estimate

For $3\nmid c$ I claim

$$
\left|\frac1L\sum_{x=0}^{L-1}e_{3^D}(c4^x)\right|\le3^{-5.4}
\qquad (2\le D\le h+k).
\tag{19}
$$

For $D\le E+1$ the mean vanishes. The powers traverse the full coset of residues congruent to 1 modulo 3 in complete periods, since $\nu_3(4^j-1)=1+\nu_3(j)$ by repeated cubing and factoring out the part of $j$ prime to 3.

### Polynomial reduction

For $D>E+1$ put

$$
d=\left\lceil\frac{4D-E}{3E}\right\rceil,\quad
a=\left\lfloor\frac{D-E/4}{d}\right\rfloor,\quad
v=D-ad,\quad r=d-1,\quad s=1568,\quad K=r(r+1)/2.
$$

Then $2\le d\le15$, $E/4\le v<E/4+d$ and $3E/8-1<a\le3E/4$. The lower bound follows from $D-E/4>3E(d-1)/4$. In particular $a>v$. Split the exponent $x$ into classes $x=x_0+3^{a-1}n$. Each class has length $N=3^{E-a+1}$. With $A=4^{3^{a-1}}-1$ we have $\nu_3(A)=a$. In $(1+A)^n$ the terms above degree $d$ vanish modulo $3^D$, since $(d+1)a>D$.

The character on each class equals $e(P(n))$ for a degree-$d$ polynomial. For term $j$ use $c4^{x_0}A^j\binom nj$ modulo $3^D$, cancelling the power of 3 in $j!$ against $A^j$ and inverting its unit part modulo $3^D$ before dividing the polynomial by $3^D$. Thus if $\alpha$ is its leading coefficient, $d\alpha$ has exact denominator

$$
q=3^{v+\nu_3((d-1)!)},\qquad 3^{E/4}\le q\le 3^{E/4+50}.
\tag{20}
$$

### Moment of the shifted mean

Set $Z=N/3^{16}$. Replacing the mean on $0\le n<N$ by $B$, the average of $e(P(n+z))$ over those $n$ and $1\le z\le Z$, changes it by at most $2/3^{16}$. Jensen gives

$$
|B|^{2s}\le\frac{1}{NZ^{2s}}\sum_{n<N}\left|\sum_{z=1}^Z e(P(n+z))\right|^{2s}.
$$

Expand the $s$-th power inside the square and group its tuples by sums of the first $r-1$ powers of the shifts. There are at most $s^{r-1}Z^{K-r}$ groups, so Cauchy–Schwarz costs that factor. Within each group the phases from powers below $r$ are common. The coefficient of $z^r$ is $d\alpha n+\beta$ with constant $\beta$, and that of $z^d$ is independent of $n$. Thus after removing the common phase, the group sum is $\sum_b C_b e(d\alpha n b)$ where $b$ denotes the sum of the $r$-th powers and $|C_b|$ is at most the corresponding tuple count.

Complete the nonnegative square over $n$ to whole periods of length $q$, costing at most $1+q/N$ in the average. Orthogonality groups the $b$'s by residue modulo $q$. Each residue has at most $1+sZ^r/q$ possible values. Cauchy–Schwarz then reduces to the sum of the squared exact counts over groups and $b$, precisely $J_{s,r}(Z)$. For $r\ge2$ the lower bound on $a$ gives $Z\le3^{E/2}$. For $r=1$ the direct moment bound holds at every length. By (18),

$$
\begin{aligned}
|B|^{2s}
&\le s^{r-1}Z^{-r}(1+q/N)(1+sZ^r/q)\,3^{20034}\\
&\le3^{20034+200-E/4}.
\end{aligned}
\tag{21}
$$

In the second line $N\ge3^{E/4+1}$, $Z^r\ge3^{E/4-15}$ and $1+q/N\le3^{50}$. Thus $s^{r-1}3^{50}(3^{15}+s)<3^{200}$ suffices. Since $(37500-20234)/3136>5.5$, restoring the shift error $2/3^{16}$ gives (19).

## 6. Counting paths with their residue weights

Set $D_*=2kL$. Independently choose $x_j$ uniformly from $0,\ldots,L-1$ for $0\le j<k$. Set $\epsilon_0=0$ and take independent fair bits $\epsilon_j$ for $1\le j<k$. Put one odd bit in each window at zero-based position $2[L(k-1-j)+x_j]+\epsilon_j$, leaving the other bits zero. There are exactly $j$ ones to its right. The condition for reaching 4 from a start in $a_0\bmod3^h$ is

$$
F=\sum_{j<k}3^j2^{\epsilon_j}4^{L(k-1-j)+x_j}+3^ka_0-4^{kL+1}
\equiv0\pmod{3^{h+k}}.
\tag{22}
$$

Let $Y=(4^{kL+1}-o(w))/3^k$ when integral and set the payoff equal to $P(Y\bmod 3^h)$ in this case, zero otherwise. Integrality makes the word legal at 4 and its start positive. Let $\mathcal M$ denote the mean payoff. We will prove $3^k\mathcal M>1/8$ directly. Coverage of every residue would suffice, but only the weighted sum is needed.

For $c\bmod3^{h+k}$ put $\widehat P(c)=3^{-h}\sum_{a_0\bmod3^h}P(a_0)e_{3^h}(ca_0)$. Fourier inversion of (22), multiplied by $P(a_0)$ and summed over classes, gives

$$
3^k\mathcal M=\sum_{c\bmod3^{h+k}}\widehat P(c)\,
\mathbb E\, e_{3^{h+k}}\!\left(c(o(w)-4^{kL+1})\right).
$$

Fix the $\epsilon_j$ temporarily. The constant and both order-three terms each contribute the mean of $P$, since the last odd position is even. For order $3^D$ with $2\le D\le E+k$, the window $j=\max(0,D-E-1)$ has reduced exponent between 2 and $E+1$, so its mean vanishes. At higher orders every window has reduced exponent at least 2. Formula (19) bounds the joint mean by $3^{-5.4k}$ by independence. This holds for every parity choice.

Every $\widehat P$ coefficient occurs $3^k$ times. Parseval and Cauchy–Schwarz bound the absolute contribution of all the higher orders by

$$
3^{k+h/2-5.4k}\|P\|_2=3^{-14600}\|P\|_2,
\qquad \|P\|_2^2=3^{-h}\sum_{a_0}P(a_0)^2 .
$$

By the packing estimate $0\le P\le V_T\le C_T$ since each free prefix costs at most $C_T2^{-d}$. Also $3^{-h}\sum P\le1$. Therefore $\|P\|_2\le\sqrt{C_T}<1000$. The error is below $1/16$, whereas the three principal terms together exceed $3/16$ by (17). This proves the claimed payoff.

There are $2^{k-1}3^{Ek}$ equally likely distinct words. For each legal one, prepend all legal length-$q$ words at its start $Y$. The final $D_*=2kL$ bits recover the match and the first $q$ bits recover the prefix. Each start determines a unique word at the common depth, so there is no double counting. From (17),

$$
W_{q+D_*}\ge
2^{k-1}3^{Ek}\frac{3^k}{2^{D_*}}\mathcal M
>\frac{2^k3^{Ek}}{16\cdot2^{D_*}}\qquad(q\ge T).
$$

Apply (2) to get (1). In particular $Ek=26{,}850{,}000{,}000$ and $2^k3^{Ek}>64\mu$.

**Verification boundary.** The new argument uses a finite Fourier calculation, the induction across blocks, a change to the tested suffixes, the moment bound and the weighted path count. The companion program checks the numerical ingredients, including integer rounding for the finite certificate, and selected finite identities. These arguments have not been formalized in Lean. No claim about a uniform time to reach 1 follows from the estimate.

[Previous argument](Collatz-optimized.md) · [Verification program](Collatz-windows-check.py) · [Positive density review](Positive-natural-density.md)
