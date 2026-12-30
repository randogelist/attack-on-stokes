# Reducing the starting depth using the local estimates

This calculation uses only the argument in the tested revision [2c3f98d389c2](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Check.lean). The first Lean-verified improvement gives the following bound. Section 5 gives the next improvement. [Weighted carries](Weighted-carries.md) gives the strongest verified result in this package.

$$
\delta\ \ge\ \frac{4^{-3^{T-1}}}{8\ln(4/3)},\qquad T=2^{493253}.
$$

The depth replaces an integer whose base-ten logarithm was about $1.2491\cdot10^{47237}$. The resulting guarantee is still much smaller than the [separate bound using Banthia's work](Density-bound.md). The rational inequalities are checked in [verify.py](verify.py). [SharpBound](SharpBound.lean) and [SharpOrdinary](SharpOrdinary.lean) verify this first bound. See [the verification report](Verification.md) for the later improvement and build details.

## 1. Change the order and the damping budget

Follow [EffectivePrimitive](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/EffectivePrimitive.lean) with coefficient order $k=12$, damping count $M=2850$, $K=2M+1=5701$, $d=100(K+1)$ and $\varepsilon=2^{-75}$. The damping factor is $\theta=(1+\cos(\pi/14))/2$. From $3.141592<\pi<3.141593$ and $\sin x\ge x-x^3/6$ in this range, $\sin(\pi/28)>0.111964$, hence $\theta<0.987465$.

For enough damping events use the term $\theta^M$ directly. For too few events use the bound $2(K+1)\varepsilon$ from §2. The total factor after paying for the recursive coefficient is at most

$$
20^{12}\big(0.987465^{2850}+2(K+1)\varepsilon\big)
\le 1-1/2048.
$$

This leaves a fraction $1/2048$ for the atypical paths. The original typical-path estimate, which pays a factor of $20^k$, is unchanged.

## 2. Bound the binary scale directly

In [EffectiveScale](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/EffectiveScale.lean), let $r\ge 2^U$, $U=246592$, $m=\lfloor\log_2 r\rfloor$ and $L_0=\lfloor r/d\rfloor$. The cost divided by $K+1$ is

$$
(r+1)(3/2)(121/128)^{L_0}+
\frac{(13(m+1)+1)^K}{\sqrt{L_0+1}}.
$$

For the second term we only need

$$
d(13(m+1)+1)^{2K}2^{150}\le 2^m.
$$

At $m=U$ this is a direct integer comparison. At $U-1$ it fails. For $m\ge U$, Bernoulli's inequality gives

$$
\left(1-\frac{13}{13(m+2)+1}\right)^{2K}
\ge 1-\frac{26K}{13(m+2)+1}\ge\frac12.
$$

Thus the left side grows by at most two at each increment, and the bound persists. Since $2^m\le r<d(L_0+1)$, the second term is at most $\varepsilon$.

For the first term retain the original geometric bound $G(k,q)=2^k k!/[q(1-q)^k]$. Put $T_0=\lceil(3d/2)G(2,121/128)/\varepsilon\rceil$. One checks $(T_0+1)d\le2^U$, so $L_0\ge T_0+1$. The first term is at most $\varepsilon$ by the original geometric estimate and $r+1\le d(L_0+1)$. Also $100(m+1)\le2^m$ at $U$ and hence beyond. This verifies all scale hypotheses. The large overestimate came from using a general polynomial-times-geometric bound to choose the binary exponent. Here only the single integer comparison and its monotonicity are needed.

## 3. Carry the estimate through the induction

Take $C=2^{12U}$ and $B=20G(12,999/1000)$. For $i<2^U$, the trivial coefficient bound gives $(i+1)^{12}\operatorname{coeff}\le C$. For $i\ge2^U$ use §2 at $r=i$. The short-word estimate is bounded by $B$. In the long-word induction the typical contribution after normalization is at most $(1-1/2048)C$ by §1, and the atypical contribution is at most $B$. Since $2048B\le C$, induction closes. This replaces the split into equal halves in the original proof.

Now apply the same proof as [EffectiveJoint](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/EffectiveJoint.lean) at order nine, which consumes order twelve for the coefficients. Replace the coefficient bound in that proof by $C$. We get $j^9\operatorname{err}(j)\le A2^j$ with

$$
 A=128^{12}\left(4G(12,3/4)+3(3^{128}+1)C\right).
$$

## 4. Pay for the tail once

In [Rate](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Rate.lean), for $t\ge50000$ put $j=\lfloor t/100\rfloor\ge500$. Hence $t+1\le100(j+1)\le101j$. Both caps are bounded by $(3^{40}+1)(t+1)^2$. Substituting the order-nine bounds for the two terms in the one-step estimate gives total loss at most $L/(t+1)^7$, with

$$
L=(3^{40}+1)101^9\left(A+G(9,99/100)\right).
$$

For the geometric term one uses $j^9(99/100)^{j+1}\le G(9,99/100)$. Exact arithmetic verifies $2^{6\cdot493252}<4L\le2^{6\cdot493253}$. Consequently for $t\ge T=2^{493253}$ the loss is at most $(L/T^5)/(t+1)^2$ and $(L/T^5)/T\le1/4$. The existing [close_at argument](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Close.lean) then yields the claimed bound. The selected exponents minimize these final integer comparisons for this particular choice of parameters. This does not imply a globally optimal depth.

## 5. A second improvement using all twelve orders

Use the order $k-1$ estimate for small indices in the proof of the order $k$ estimate. Write $C_k=2^{P_k}$, starting at $P_0=0$ from the trivial coefficient bound. For $i<2^{U_k}$,

$$
(i+1)^k\operatorname{coeff}
=(i+1)\big((i+1)^{k-1}\operatorname{coeff}\big)
\le 2^{U_k} C_{k-1}.
$$

Thus it suffices to add $U_k$ to $P_{k-1}$ at each step. For larger indices use the same strong induction in $i$ and the same $2047/2048$ budget as before. Each row has its own $M$ and $K=2M+1$. The proof uses the common upper bound $100(K+1)\le570200$ and $\varepsilon=2^{-75}$ throughout. [LadderScale](LadderScale.lean) proves the scale estimates, [LadderStep](LadderStep.lean) proves the induction and [LadderCert](LadderCert.lean) checks the table.

| Order $k$ | Damping count $M$ | Cutoff $U_k$ | Cumulative $P_k$ |
|---:|---:|---:|---:|
| 1 | 238 | 17117 | 17117 |
| 2 | 476 | 36079 | 53196 |
| 3 | 713 | 55727 | 108923 |
| 4 | 950 | 75879 | 184802 |
| 5 | 1188 | 96482 | 281284 |
| 6 | 1425 | 117292 | 398576 |
| 7 | 1663 | 138440 | 537016 |
| 8 | 1900 | 159811 | 696827 |
| 9 | 2138 | 181260 | 878087 |
| 10 | 2375 | 202879 | 1080966 |
| 11 | 2613 | 224703 | 1305669 |
| 12 | 2850 | 246592 | 1552261 |

The final loss satisfies $4L\le2^{414}C_{12}=2^{1552675}\le(2^{258780})^6$. The argument in §4 therefore applies at **$T=2^{258780}$**. [LadderBound](LadderBound.lean) proves the resulting lower bound for the ordinary density and a strict rational finite-witness consequence. The cutoffs were selected to give convenient short integer certificates. No minimum over all choices is claimed.
