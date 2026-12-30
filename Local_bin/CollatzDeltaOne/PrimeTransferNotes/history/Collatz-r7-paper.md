# An explicit Collatz density floor beyond the r7 threshold

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · Proposed mathematical proof · Awaiting Lean verification**

Let $\delta$ be the natural density of positive starts which reach 1 under the ordinary Collatz map. My proposed bound is

$$
\boxed{\displaystyle \delta\ \ge\ \frac{3^{2^{33}}}{4\mu\,2^{D_*+7}}\ >\ 2^{-D_*},
\qquad D_*=2^{34}\,3^{\,3\cdot2^{32}},\quad\mu=\tfrac12\log(4/3).}
\tag{1}
$$

This exceeds the prescribed lower bound in [COLLATZ_EXPLICIT_NATURAL_DENSITY](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Statement.lean#L16-L38). The floor is still extremely small. The value of $\delta$ and the equality $\delta=1$ remain unresolved.

| Quantity | Earlier paper estimate | This argument |
|---|---:|---:|
| Depth from which inverse mass persists | $2^{528}$ | $2^{39}$ |
| Ternary digits needed at that depth | $2^{527}+45$ | $2^{38}$ |
| Depth used to reach a suitable target | less than $2\cdot3^{2^{527}+44}$ | $2^{34}3^{3\cdot2^{32}}$ |

The earlier estimate is in the [arithmetic note](Arithmetic-first.md). I use the project definitions at [2c3f98d389c2](https://github.com/randogelist/attack-on-stokes/commit/2c3f98d389c222d83b460e896d1293f039b49034) and its existing native work check. The new estimates in Sections 2–6 are on paper. The [companion program](Collatz-r7-check.py) checks numerical comparisons and small instances. No new Lean target or kernel replay was run.

## 1. Reduction to finite inverse weights

Use the shortcut $H(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. This preserves the event of ever hitting 1. A forward parity word $w$ has length $t$, weight $|w|_1$ and offset $o(w)$ given by

$$
2^t H^t(n)=3^{|w|_1} n+o(w),\qquad
o(uv)=2^{\operatorname{len}(u)}o(v)+3^{|v|_1}o(u).
$$

The [word identity](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Block.lean#L33-L54) gives this formula for concatenation. A word is legal at terminal $y$ when $2^t y\equiv o(w)\pmod{3^{|w|_1}}$. The [reverse construction](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Orbit.lean#L112-L159) realizes it at a positive integer whenever $y>0$. Each reverse step doubles or takes the permitted odd predecessor $(2y-1)/3$. The starting integer determines its word uniquely.

Let $M_t(y)$ sum $3^{|w|_1}/2^t$ over all legal words ending at $y$. Then $W_t=M_t(4)$ is the project's [inverse weight](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Inverse.lean#L16-L28). The [mass comparison](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Inverse.lean#L135-L155) and [density limit](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Assemble.lean#L21-L39) imply

$$
W_t\ge c\ \text{eventually}\quad\Longrightarrow\quad\delta\ge c/(4\mu).
\tag{2}
$$

It will suffice to find a residue class on which $M_t(y)>2^{-7}$ for every $t\ge T=2^{39}$ and a single start $y$ in that class reaching 4 in $D_*$ shortcut steps with exactly $2^{33}$ odd departures. Sections 2–4 find the class. Section 5 reaches it.

## 2. A stronger bound for the primitive Fourier coefficients

Use $e(x)=\exp(2\pi\mathrm i x)$ and $e_D(a)=e(a/D)$. For $3\nmid z$, put $D=3^{i+1}$ and

$$
F(t,i,z)=2^{-t}\left|\sum_{\operatorname{len}(w)=t,\ |w|_1=i} e_D(z\,o(w))\right|.
$$

This is [coeff](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Pair.lean#L16-L47) after cancelling the common factor $3^j$ from the frequency and denominator when the total weight is $i+j$. Define

$$
B(x)=\begin{cases}x/2&0\le x\le16,\\
8+0.16(x^2-256)&x\ge16.\end{cases}
\qquad U(i)=2^{-B(\log_2 i)}\ (i\ge1),\quad U(0)=1.
$$

**Claim.** For every $t,i,z$ as above,

$$
F(t,i,z)\le U(i).
\tag{3}
$$

The proof inducts on word length $t$, including when a removed block contains no ones. Write $p_n(j)=2^{-n}\binom nj$ with value zero off its support. We use $\max_j p_n(j)\le1/\sqrt{n+1}$, which follows by induction from the central binomial ratios. For fixed $i\ge1$ the maximum over $t$ occurs at $2i-1,2i$. This proves (3) for $i\le2^{16}$ by the triangle inequality. The case $i=0$ is immediate. For $i>2^{16}$ and $t<1.7i$, the raw binomial bound is at most $e^{-i/9000}$, sufficient by the comparison at the end of this section.

### How to remove a suffix

Assume $t\ge1.7i$. Let $Z$ be the centered representative of $z2^t\bmod D$, and let $\ell=\nu_2(Z)$. This is finite since $3\nmid z$. In particular $\ell\le(i+1)\log_2 3-1$. For a suffix $w$ of length $N$ and weight $s$ its phase in the split coefficient is

$$
e_D(Z\,2^{-N}o(w)),
$$

with the inverse of 2 taken modulo $D$. The remaining coefficient has length $t-N$, weight $i-s$ and denominator $3^{i-s+1}$. It depends on $s$ alone for fixed $N$. Terms with $s>i$ are zero. Thus one may sum suffix phases at fixed weight **before** taking absolute values. The normalized sum of those absolute values over weights will be called $G$. A restriction on the total removed weight can only lower this sum. For the excluded weights we may instead use their original binomial probabilities.

If $s\le qi$ with $q<1$, put $x=\log_2 i$, $\lambda=-\log_2(1-q)$. The induction cost is bounded by

$$
\frac{U(i-s)}{U(i)}
\le 2^{0.16(2x\lambda-\lambda^2)}.
\tag{4}
$$

For $0\le x\le16$ the linear branch lies above the extension of the quadratic branch. This proves (4) even for a step that crosses 16.

### Short divisibility length

If $\ell<100$, remove 51 pairs. After $v$ pairs with cumulative weight $s_v$, let $b_v$ be centered modulo $D$ for $Z3^{s_v}4^{-(v+1)}$. If $c_v$ is the next pair weight then $4b_{v+1}=3^{c_v}b_v+m_vD$. A pair has multiplier 1 unless $c_v=1$, in which case combining the two mixed words gives $|\cos(\pi b_v/D)|$ by the [pair expansion](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Pair.lean#L100-L133).

Some $v=0,\ldots,50$ must have $|b_v|\ge D/14$. Otherwise $|4b_{v+1}-3^{c_v}b_v|<D$ for the 50 links, forcing all carries to vanish. Then $4^{50}\mid b_0$ and $Z=4b_0$ since $|4b_0|<D/2$, contradicting $\ell<100$. At the first such $v$ the pair is mixed with conditional probability one half. All other multipliers are at most one. Hence $G\le(1+\cos(\pi/14))/2\le0.99$. This is also the single-event case of [the charged product estimate](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Paths.lean#L208-L222).

Multiplying by the induction cost for $s\le102$ gives at most $0.99(1-102/65536)^{-5.12}<0.999$. Here and below a fixed removal budget $c$ costs at most $(1-c/65536)^{-5.12}$, since $\log_2 i\cdot[-\log_2(1-c/i)]$ decreases with $i\ge65536$ for $0<c\le1024$.

### Longer divisibility and sign cancellation

For $\ell\ge100$, choose integers $r,m,g$ with $r+m=\ell$ and remove $N=\ell+g$ bits. Split the removed word as $AR$, with $R$ the last $r$ bits. Since $Z=2^\ell s_0$ with $s_0$ odd, the exact phase is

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

For $100\le\ell<1024$, take $r=\ell-1$, $m=g=1$. The second factor in (5) gives opposite signs on the two mixed words of $A$ because their offsets are 1 and 2. Thus $G\le1/2+2(0.966)^{99}<0.57$ after the replacement error. The cost for removing at most 1024 bits is less than 1.1 by (4).

For $\ell\ge1024$ take

$$
r=\lceil48\log_2\ell\rceil,\quad m=\ell-r,\quad
g=\lceil\log_2\ell\rceil+2,\quad Q_g=2^{g-2}.
$$

Then $m\ge\ell/2$, $Q_g\ge\ell$ and $N\le1.586i<t$. The last inequality uses $\log_2 3<1.585$ and $i\ge65536$. The error in (6) is at most $2\ell^{-3/2}$ because $0.966^{48}<1/4$.

Factor $A$ as a length-$g$ word $v b$ followed by $m$ bits, with $b$ a single bit. Fix the total weight $K$ of $A$. Put $x_v=3^{-|v|_1}o(v)\bmod 2^g$. The second phase in (5) depends on $v b$ through $3^{-|vb|_1}o(v b)\equiv x_v+2^{g-1}b\bmod2^g$. Everything else in that phase is the odd factor $a3^K$ where $a=-s_0D^{-1}3^{|R|_1}$. The normalized contribution at weight $K$ therefore equals, up to a common unit complex factor,

$$
2^{-g}\sum_{\operatorname{len}(v)=g-1}
 e_{2^g}(a3^Kx_v)\,\Delta p_m(K-|v|_1),
\qquad \Delta p(j)=p(j)-p(j-1).
\tag{7}
$$

This difference is the main saving. We kept both signs until their total weights matched.

Replace each shift $|v|_1$ by $c=\lfloor(g-1)/2\rfloor$. The cost summed over all $K$ is at most $2\sqrt g/m$. Indeed $\|\Delta p_n\|_1=2\max p_n$ by unimodality. Splitting $m$ into two nearly equal parts and convolving the first differences gives $\|\Delta^2p_m\|_1\le8/m$. Telescope the shifts and use $\mathbb E\,||v|_1-c|\le\sqrt g/2$ and $2^{-g}\sum_v1=1/2$.

### Orthogonality after pairing

Set $A_K=2^{-g}\sum_v e_{2^g}(a3^Kx_v)$. Then

$$
\sum_{K\bmod Q_g}|A_K|^2=1/8.
\tag{8}
$$

The $x_v$ are distinct modulo $2^{g-1}$ since $-x_v$ is the unique starting parity class of $v$ modulo $2^{g-1}$. This follows by lifting one bit at a time, or by reducing the affine word identity modulo $2^{g-1}$. The powers of 3 modulo $2^g$ have order $Q_g$ since $\nu_2(3^{2^j}-1)=j+2$ for $j\ge1$. Together with their negatives they give all odd residues, with no overlap modulo 8. The sum of the character of $x_v-x_{v'}$ over odd frequencies is zero for $v\ne v'$ and $2^{g-1}$ on the diagonal. The positive and negative frequency sets give equal square sums by conjugation. This proves (8).

The identity $\Delta p_m(j)=2(1-2j/(m+1))p_{m+1}(j)$ and Cauchy–Schwarz bound the remaining sum of absolute values by

$$
\sum_K |\Delta p_m(K-c) A_K|
\le\sqrt{\frac{1/Q_g+1/\sqrt m}{2(m+1)}}.
$$

Here each residue modulo $Q_g$ has binomial probability at most $1/Q_g+\max p_{m+1}$. To see this, decompose the unimodal probability mass into nested intervals by height. Each interval has at most its length divided by $Q_g$, plus one, representatives in a fixed class.

Together these estimates yield

$$
G\le \sqrt{\frac{1/Q_g+1/\sqrt m}{2(m+1)}}+
       \frac{2\sqrt g}{m}+2\ell^{-3/2}
\le\begin{cases}
4\ell^{-3/4}&\ell\ge1024,\\
1.4\ell^{-3/4}&\ell\ge65536 .
\end{cases}
\tag{9}
$$

For the first line use $m\ge0.5\ell$, for the second $m\ge0.98\ell$. With $m\ge b\ell$ and $g\le\log_2\ell+3$, the three terms after multiplying by $\ell^{3/4}$ are at most $\sqrt{(\ell^{-1/2}+b^{-1/2})/(2b)}$, $2\sqrt{\log_2\ell+3}/(b\ell^{1/4})$ and $2\ell^{-3/4}$. Each decreases on these ranges.

### Closing the induction

- If $1024\le\ell<i/4$, use $s\le N\le1.02\ell$. Convexity of $-\log_2(1-q)$ gives $\lambda\le(4\ell/i)\log_2(1/0.74)$. Since $x/i$ decreases, $0.32x\lambda\le0.15\log_2(4\ell)$. The product of (9) with (4) is at most $4\ell^{-3/4}(4\ell)^{0.15}<0.1$.
- If $i/4\le\ell<i$, keep $s\le0.60i$. Then $\lambda<4/3$ and the product is at most $4\cdot4^{3/4}i^{-3/4+0.32(4/3)}<1/3$. The omitted binomial tail with $N\le1.02i$ is at most $e^{-i/9000}$.
- If $\ell\ge i$, keep $s\le0.8025i$. Then $2.3<\lambda=\log_2(400/79)<75/32$. The induction cost is at most $(9/16)i^{3/4}$ by (4), so the product is bounded by $1.4\cdot9/16$. Since $N\le1.586i$, the binomial tail is at most $\exp[-2(0.0095)^2i/1.586]\le e^{-i/9000}$.

All binomial tails here use the fair-bit estimate $\Pr(X-N/2\ge z)\le e^{-2z^2/N}$, obtained by applying $\cosh(v/2)\le e^{v^2/8}$ and optimizing the exponential moment. Excluded weights cost at most $2^{B(x)}e^{-i/9000}<0.18$ relative to $U(i)$. Its maximum on $i\ge65536$ is at the left endpoint since $0.32\log_2 i/i<1/9000$ there and decreases. The largest of the displayed long-block costs plus this error is below one. This completes the proof of (3).

## 3. From coefficients to the histogram error

Let $t\ge T=2^{39}$, $u=t+1$, $d=\lfloor t/10\rfloor$, $y=\log_2 d$. Use the [project error](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Words.lean#L20-L33). For words of length $d$ and weight $h$ let $f_h$ be their offset histogram modulo $3^{h+1}$. Then

$$
\operatorname{err}(d)=\sum_h\sum_x
|2 f_h(x)-f_h(x+3^h)-f_h(x+2\cdot3^h)|.
$$

Split at $a=\lfloor d/5\rfloor$, $b=d-a$. Let $i,j$ be the two weights with $h=i+j$. By the concatenation identity, the layer is the convolution of the first histogram scaled by $3^j$ with the second scaled by $2^a$. The triangle inequality sums the layer defects as in [Layers](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Layers.lean#L119-L150).

**Truncations.** Put $w=4\sqrt{dy}$. Restrict to $|i-a/2|\le w$, $|j-b/2|\le w$. Also discard second words that have any suffix of length $v\ge v_0=\lceil1000y\rceil$ with weight $>0.6v$. The normalized discarded mass is at most $4e^{-32y}+51e^{-20y}$ by summing the binomial tail bounds. Each discarded word costs at most four units of defect. This contributes at most $2^8d^{-28}$ to the normalized error.

Since $d\ge2^{35}$, we have $w/d<1/1100$. The retained weights satisfy $i\ge0.099d\ge u/102$ and $h+1\le0.5019d$, so $3^{h+1}\le2^b$. For $x=\log_2 u\ge39$ the exponent obeys

$$
B(\log_2 i)\ge B(x-\log_2 102)\ge134+10(x-39).
$$

The last step follows by evaluating the quadratic and its slope using $\log_2 102<6.68$.

**Energy.** For the retained length-$b$ words of weight $j$ let $p_{ij}$ be their scaled residue histogram and $E_{ij}^2=3^{h+1}\sum_x p_{ij}(x)^2$. Write $\mathcal R_j$ for that set of words. The [fiber estimate](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Energy.lean#L79-L133) works on each retained subset and gives

$$
E_{ij}^2\le3^{h+1}\#\mathcal R_j+2\sum_{v\in\mathcal R_j}o(v).
$$

In fact the offsets in each fiber are distinct with the same residue since $2^a$ is a unit. Distinctness follows from parity coding at fixed weight. Thus a fiber of size $n$ has offset sum at least $3^{h+1}n(n-1)/2$.

For a uniform length-$b$ word, each contribution to $2^{-b}o$ from a bit with $v$ trailing bits is the bit times $3^{\text{trailing weight}}/2^{v+1}$. For $v<v_0$ it has mean $1/4$ before truncation. For $v\ge v_0$ the retained contribution is bounded by $(3^{0.6}/2)^v/2$, and the sum of those bounds is below one. Consequently at fixed $i$ we have

$$
\sum_{j\ {\rm retained}} E_{ij}^2
\le (1+2(v_0/4+1))4^b\le512y\,4^b.
$$

There are at most $9\sqrt{dy}$ possible indices of either type. Apply [fourier_energy](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzUniformPrefixBound/Spine/Fourier.lean#L176-L184) to each layer. Its defect is at most $3E_{ij}2^aU(i)$ by (3), since the defect multiplier vanishes on frequencies divisible by 3. Cauchy–Schwarz in $j$, followed by summation over $i$, yields

$$
2^{-d}\operatorname{err}(d)
\le 2^{11}d^{3/4}y^{5/4}2^{-134}(u/T)^{-10}+2^8 d^{-28}.
\tag{10}
$$

## 4. Preserving mass from depth 2³⁹

This section changes the parameters in [the earlier construction](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Rate.lean#L39-L69). Define a good word by requiring every suffix of length $v$ to have weight at most $0.505v+1$. Let $C(m,d;Y)$ be the legal inverse mass at positive terminal $Y$ from words of length $d+m$ with their final $m$ bits good and their first $d$ bits unrestricted. Set $V_t(Y)=C(t-d,d;Y)$ with $d=\lfloor t/10\rfloor$. In particular, the mass of the fully good words is at most $V_t(Y)$, and $V_t(Y)\le M_t(Y)$.

### Packing and the two changes

For a good word of length $p$, its offset divided by $2^p$ is bounded by $3/(2-3^{0.505})<12$, by summing the suffix contributions. For the legal good words at terminal $Y$, count their starting points modulo $3^l$. Whenever $0.505p+1+l\le5p/8$, the mass in each class is at most

$$
13(p+1)/3^l .
\tag{11}
$$

Indeed, at fixed weight $i$, the offsets in that class are distinct and congruent modulo $3^{i+l}$, since $2^pY=3^i n+o(w)$. Hence the number is at most $12\cdot2^p/3^{i+l}+1$. Multiply by $3^i/2^p$, use $3^{i+l}\le2^p$ and sum over at most $p+1$ weights. This is the [packing argument](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Cap.lean#L68-L116) with the smaller offset bound.

First extend the free block from $d$ to $d+1$ keeping the tested suffix length $m=t-d$. At a starting point $z$ of that suffix, the free-mass increment is $\sum_{j=0}^d 3^j2^{-d-1}G_j(z)$ by [mass_step](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Variation.lean#L132-L174). Here $G_j$ is periodic modulo $3^{j+1}$ and the sum of its absolute values over one period, summed over $j$, is at most $\operatorname{err}(d)$. Applying (11) at $l=j+1$ bounds the absolute change by $13(m+1)2^{-d}\operatorname{err}(d)$. This calculation concerns only the unrestricted mass and does not change the histogram identity.

If the free length does not increase at $t+1$, we must now require one more good bit. Put $n=\lfloor t/1000\rfloor$ and $p=m+1-n$. A lost word has a good suffix of length $m$ but fails the test at $m+1$. Its last $p$ bits are good and the preceding $n$ bits have weight greater than $0.505n$. For any fixed word of length $n+d$ to the left of the $p$ bits, of weight $j$, legality selects one class modulo $3^j$ at their starting points. By (11) the combined mass for that fixed word is at most $13(p+1)2^{-(n+d)}$. Summing over the unrestricted $d$ bits and the atypical $n$ bits bounds the loss by $13(p+1)e^{-n/20000}$. If the free length increases there is no such loss.

Both uses of (11) are valid. In the first $m\ge0.9t$ and $l\le d+1$. In the second $p\ge0.899t$ and $l\le d+n\le0.101t$. These inequalities give $0.505p+1+l<5p/8$ with room in the respective applications.

### Summed loss and initial mass

Use $d^{3/4}\le u^{3/4}/4$ and $y^{5/4}\le2^7(u/T)^{1/4}$. The latter follows since $(\log_2 u)^{5/4}u^{-1/4}$ decreases for $u\ge T$. The leading term in (10) is then at most $2^{-118}u^{3/4}(u/T)^{-39/4}$. Both the discarded term and $e^{-n/20000}$ together fit within a second copy of this quantity. Indeed $d\ge2^{35}(u/T)$ and $n/20000\ge200(u/T)$, and each term is at most $2^{-120}(u/T)^{-9}$. Thus the total step loss is bounded by $2^{-113}u^{7/4}(u/T)^{-39/4}$. Summing over $t\ge T$ gives

$$
V_q(Y)\ge V_T(Y)-\frac{2^{-113}T^{11/4}}{7}>V_T(Y)-2^{-8}
\qquad(q\ge T).
\tag{12}
$$

To initialize, read a fair word backward and let $S_v$ be its running number of ones. The process $\exp(0.04(S_v-0.505v))$ is a nonnegative supermartingale because $\cosh(0.02)\le e^{0.0002}$. Stopping at the first barrier failure or time $T$ shows that the probability of goodness is at least $1-e^{-0.04}$. Goodness and $S_T\le T/2$ are both decreasing events and therefore positively correlated. This follows by conditioning one bit at a time, since two decreasing functions of a single fair bit have nonnegative covariance. By symmetry their intersection has probability at least $(1-e^{-0.04})/2>2^{-6}$.

Let $h=T/2=2^{38}$. Average the legal mass of these retained words over terminals modulo $3^h$. A word of weight $i\le h$ selects one class modulo $3^i$ and so contributes $2^{-T}$ on average. Some class $a\bmod3^h$ has retained mass greater than $2^{-6}$. The estimate holds for every positive representative. By (12),

$$
M_q(Y)>2^{-7}\qquad(q\ge T,\quad Y\equiv a\bmod3^h,\quad Y>0).
\tag{13}
$$

## 5. Reaching the class by a prescribed depth

A pure doubling chain might need on the order of $3^h$ steps. Instead we choose positions for $k$ odd bits in disjoint windows. The following constants will be used only in this section.

$$
b=2^{28},\quad m=46b,\quad E=48b,\quad
L=3^E,\quad k=32b,\quad h=1024b,\quad D_*=2kL .
$$

### An exponential sum over a window

For $3\nmid c$, define $S_D(c)=L^{-1}\sum_{x=0}^{L-1}e_{3^D}(c4^x)$. Let $A_0=0$ and $A_{r+1}^2=6\cdot3^{-b}+A_r$ with nonnegative square root. Then

$$
2\le D\le E+1+rm\quad\Longrightarrow\quad |S_D(c)|\le A_r .
\tag{14}
$$

For $D\le E+1$, powers of 4 traverse all residues congruent to 1 modulo 3 in complete periods. Indeed $\nu_3(4^j-1)=1+\nu_3(j)$ by repeated cubing and factoring out the part of $j$ coprime to 3. The complete character sum over that coset is zero for $D\ge2$.

For the induction step with $D>E+1$, average the shifted sums with shifts $s_v=3^{m-1}v$, $0\le v<3^b$. The change in the mean is at most $2\cdot3^{-b-1}$ since $E=m+2b$. Thus the squared magnitude changes by at most $4\cdot3^{-b-1}$. Apply Cauchy–Schwarz in $x$ to the shifted mean and expand the square of the average over $v$. The diagonal costs $3^{-b}$. For $v\ne w$ the coefficient $c(4^{s_v}-4^{s_w})$ has 3-adic valuation $m+\nu_3(v-w)$, between $m$ and $m+b-1$. Cancelling this factor gives another sum with exponent at least 2 and at most $E+1+rm$ when the original exponent was at most $E+1+(r+1)m$. The off-diagonal contribution is bounded by $A_r$. This proves (14).

Induction gives $A_r\le4\cdot3^{-b/2^r}$. Since $h+k=1056b\le E+22m=1060b$ and $b/2^{22}=64$, we obtain

$$
|S_D(c)|\le3^{-62}\qquad(2\le D\le h+k).
\tag{15}
$$

### Placing the odd steps

Independently choose $x_j$ uniformly from $0,\ldots,L-1$ for $0\le j<k$. In a forward word of length $D_*$ put a one at the zero-based position $2[L(k-1-j)+x_j]$ and zero elsewhere. These positions are distinct and the bit indexed by $j$ has exactly $j$ ones to its right. Its offset contribution is $3^j4^{L(k-1-j)+x_j}$. To reach 4 from a start in the desired class $a$ we need

$$
F=\sum_{j<k}3^j4^{L(k-1-j)+x_j}+3^ka-4^{kL+1}
\equiv0\pmod{3^{h+k}} .
\tag{16}
$$

Fourier inversion on this finite cyclic group gives $3^{h+k}\Pr(F=0\bmod3^{h+k})$ as the sum of the mean characters. The constant and the two order-three characters each contribute one, since $F\equiv0\bmod3$ identically. For a character of exact order $3^D$ with $2\le D\le E+k$, take $j=\max(0,D-E-1)$. The corresponding window factor vanishes by the complete-period case of (14). At higher orders, every factor has reduced exponent $D-j\ge2$ and is bounded by (15). Independence bounds the total magnitude of all these terms by $3^{h+k-62k}<1$. Thus the probability is positive.

Any solution of (16) gives a legal word ending at 4. The reverse construction gives a positive integer $Y=(4^{kL+1}-o(w))/3^k$ congruent to $a$ modulo $3^h$. This establishes the required access to the class without a search through all doubling exponents.

## 6. The resulting bound and its status

Concatenate any legal length-$q$ word ending at this $Y$ with the one fixed length-$D_*$ path from $Y$ to 4. Distinct initial words yield distinct starts at each fixed depth. The odd counts add, so (13) gives

$$
W_{q+D_*}\ge3^k2^{-D_*}M_q(Y)>3^k2^{-D_*-7}\qquad(q\ge T).
$$

Applying (2) proves (1). For comparison, the [project target](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Statement.lean#L16-L38) has $Q_0=2^{40}$, $L_0=3^{2^{34}}$ and lower bound

$$
\frac{0.099}{4\mu}\,\frac{(2L_0)^{Q_0}}{4^{Q_0L_0}}
\ \le\ \frac{0.099}{4\mu}2^{-Q_0L_0}\ <\ 2^{-D_*}.
$$

Here $2L_0\le2^{L_0}$, $4\mu=2\log(4/3)>0.099$ and $D_*<Q_0L_0$. This comparison does not require evaluating any of the giant powers.

**What has been verified.** The [Python checker](Collatz-r7-check.py) evaluates conservative rational bounds and tests the sign pairing, Fourier square sum and placement of bits on finite instances. The deductions for arbitrary lengths, the modified goodness condition and the window argument remain unformalized. The principal new proof obligation for Lean is (7)–(9), the cancellation at fixed total weight. The [existing positive-density pass](Positive-natural-density.md) remains the basis for the statement that a positive density exists. The proposed estimate is a lower bound only.

[Arithmetic reductions](Arithmetic-first.md) · [Density and first passage](Delta-one-assembly.md) · [Earlier quantitative pass review](Quantitative-density-update.md)
