# A two-variable Fourier bound for Peng's cubic convolution

## Result

Let $x_n$ be a nonnegative, finitely supported real sequence on the positive integers. Define

$$
 A=\sum_n x_n,\qquad v_n=n^{3/2}x_n,\qquad E_3=\sum_n v_n^2,\qquad y_n=nx_n,
$$

$$
 C=\sum_{a,b\ge1}(a+b)(a^2+ab+b^2)x_ax_bx_{a+b}.
$$

With $K=200069/100000=2.00069$, the following estimate holds.

$$
 \boxed{C\le K\left(AE_3-P-0.406\sum_n y_n^3\right)\le K A E_3.}
 \tag{1}
$$

The quantity $P$ below is a nonnegative sum of squares averaged over a Gaussian variable. All decimal constants in the proof and data are exact rationals. The proof uses a finite interval certificate, checked externally in Python with Arb. The general upper bound extends by truncation to finite $A,E_3$.

This gives partial progress on [Sai Peng, Problem 3.4, equation (3.13)](https://arxiv.org/pdf/2606.27606#page=7). The conjectured factor $2$ holds in particular whenever

$$
 P+0.406\sum_n y_n^3\ \ge\ \frac{69}{200069}\,A E_3.
 \tag{2}
$$

The separate argument in [Support103](Support103/PROOF.md) proves the factor $2$ for every sequence with at most 103 positive entries. No upper bound on the indices is needed. For [critical powers with bounded upward variation](Critical/PROOF.md) we obtain the exact factor even for arbitrarily large supports. The unrestricted conjecture remains open.

## A square depending on indices and values

For each of the 36 rational triples $(p,\alpha,\beta)$ in the rows of the certificate, use its positive weight $p$. Set

$$
 S(t,s)=\sum p\cos(\alpha t+\beta s),\qquad
 F(t,s)=e^{-2s^2/9}S(t,s).
$$

For $y_n>0$ put $\xi_n=(\log n,-\frac12\log y_n)$. With $G$ a real standard normal random variable,

$$
 \begin{aligned}
 P&=\sum_{a,b:\, y_ay_b>0}y_a^{3/2} y_b^{3/2} F(\xi_b-\xi_a)\\
 &=\sum p\,\mathbb E\left|
 \sum_{n:\,y_n>0} y_n^{3/2}
 \exp\left(i\left[\alpha\log n-\tfrac12(\beta+2G/3)\log y_n\right]\right)
 \right|^2\ \ge0 .
 \end{aligned}
$$

The equality follows by expanding the square and using the Gaussian characteristic function. The second coordinate lets the correction vary with the two amplitudes even when the ratio of indices is fixed.

## Charging each unordered pair

Write $L=K/2$. Let $h(r)=2$ for $0<r\le1$. For $r>1$ take the continuous linear interpolant on the mesh below, constant at $1$ for $r\ge5000$. The ordinates give $0<h\le2$. We distinguish $h(1+)$ from $h(1)$.

For $r=b/a$, reindex the second term to obtain

$$
 2AE_3=\sum_{a,b\ge1}\left[h(r)x_av_b^2+
             (2-h(1+r))x_av_{a+b}^2\right].
$$

Indeed the second term contributes to exactly those pairs whose second index exceeds their first.

For $a<b$ and $x_a x_b>0$ put

$$
 q=\sqrt{x_a}v_b,\quad q'=\sqrt{x_b}v_a,\quad c=\sqrt{x_a}v_{a+b},
 \quad z=q'/q,\quad s=\log(rz).
$$

Then $qq'=y_a^{3/2}y_b^{3/2}$, $rz=\sqrt{y_a/y_b}$ and $\sqrt{x_b}v_{a+b}=c/(r^{3/2}z)$. Define

$$
 H=h(r),\qquad u=2-h(1+r),\qquad v=2-h(1+1/r),\qquad
 N=\frac{1+1/r+1/r^2}{L\sqrt{1+1/r}} .
$$

Here $v$ is a scalar. The two orientations of the pair contribute to $2AE_3-2P$ an amount

$$
 q^2\big(H+2z^2-4z F(\log r,s)\big)
 +c^2\left(u+\frac{v}{r^3 z^2}\right).
$$

The certificate proves for every $r\ge1$ and $s\in\mathbb R$, with $z=e^s/r$, that

$$
 \big(H+2z^2-4zF(\log r,s)\big)
 \left(u+\frac{v}{r^3z^2}\right)> N^2. \tag{3}
$$

Here the test at $r=1$ takes $H=h(1+)$. Since the second factor is positive, AM-GM bounds the pair contribution from below by $2Nqc$. This is precisely the contribution of the two orders to $C/L$. If $x_ax_b=0$ the cubic and Fourier terms vanish and all remaining charges are nonnegative.

On the diagonal use the actual $h(1)=2$ and count each pair only once. Write $M=\sum p=F(0,0)$. After subtracting $C/L$, the diagonal remainder at $a$ is

$$
 2(1-M)q^2+u c^2-N(1)qc
 \ \ge\ 2\left(1-M-\frac{N(1)^2}{8u}\right)q^2
 \ >\ 2(0.406)y_a^3
$$

for $y_a>0$. This uses completion of a square, $q^2=y_a^3$ and the verified diagonal inequality with $u=2-h(2)$. The zero case is immediate. Summing and multiplying by $L$ proves (1).

## Certifying every ratio and amplitude

The data file contains 12,706 integer ordinates $H_i$. Divide them by $10^{12}$ and interpolate linearly starting at the right limit at $1$. Include each shared endpoint once.

| Range | 1–2 | 2–4 | 4–9 | 9–27 | 27–55 | 55–108 | 108–180 | 180–5000 |
|---|---|---|---|---|---|---|---|---|
| Steps per unit | 1200 | 400 | 200 | 100 | 50 | 25 | 5 | 1 |

Let $E(s)=\exp(s-2s^2/9)$, with maximum $E_*=\exp(9/8)$, and $R=rN^2$. Inequality (3) is equivalent to positivity of

$$
 D(r,s)=rH+\frac{2e^{2s}}r-4 E(s)S(\log r,s)-\frac{R}{U},
 \qquad U=u+\frac{v}{r}e^{-2s}.
 \tag{4}
$$

For $r\ge5000$ we have $H=u=1$ and $U\ge1$. The program checks $N(5000)^2+4ME_*/5000<1$. Both $N^2$ and $1/r$ decrease, so this covers the whole tail.

On the remaining compact interval cut at every knot of $h(r)$, $h(1+r)$ and $h(1+1/r)$. This gives 13,852 initial intervals. Each branch extends smoothly to the endpoints. We use the elementary fact that a twice differentiable function with second derivative at most $B\ge0$ on an interval of length $\delta$ lies above its chord minus $B\delta^2/8$. Subtract $Bx^2/2$ and apply concavity.

### Interpolation in the ratio

Hold $s$ fixed. The functions $H,u$ are affine in $r$ and $v$ is affine in $1/r$. Define

$$
 \tau=\frac{2}{r^2}+\frac{4|dv/d(1/r)|}{r^3 v},\qquad C_x=\sum p(|\alpha|+\alpha^2).
$$

Then $U''/U\le\tau$ by differentiating $v/r$. We have

$$
 R=\frac{r+1+2/r+1/(r^2(r+1))}{L^2},\qquad R''\ge0.
$$

Putting $j=U'/U$ gives

$$
 \left(-\frac RU\right)''
 =\frac{-R''+2R'j-2Rj^2+R U''/U}{U}
 \le\frac{R'^2/(2R)+R\tau}{u}.
$$

The second derivative of $S(\log r,s)$ in $r$ is bounded in absolute value by $C_x/r^2$. Thus

$$
 D_{rr}\le 2|H'|+\frac{4 E_* C_x}{r^2}
   +\frac{R'^2/(2R)+R\tau}{u}+\frac{4e^{2s}}{r^3}.
$$

The program bounds the right side over the whole interval and multiplies by $\delta^2/8$ to get a correction $\lambda+\mu e^{2s}$. It suffices to show $D-\lambda-\mu e^{2s}>0$ at the two endpoints for all $s$. Shared endpoints are first checked with the larger coefficient in each position. The program subdivides a ratio interval if needed.

### Interpolation in the amplitude

At each endpoint the corrected expression is

$$
 B(s)=a_0+b_0e^{2s}+\frac{c_0}{e^{2s}+d_0}-4 E(s)S(\log r,s),
$$

$$
 a_0=rH-R/u-\lambda,\quad b_0=2/r-\mu,\quad
 c_0=\frac{Rv}{ru^2},\quad d_0=\frac{v}{ru}.
$$

The checker requires $b_0,c_0,d_0>0$. For $s\le-3$ drop the exponential term and bound the fraction below by its value at $-3$. For $s\ge5$ drop the fraction and use the exponential term at $5$. In each tail $E$ is at most its value at the stated endpoint. Bound $|S|\le M$.

On $[-3,5]$ set $p_0=|1-4s/9|$, $C_y=\sum p|\beta|$ and $C_{yy}=\sum p\beta^2$. We use

$$
 \frac{B''(s)}4 \le b_0 e^{2s}+\frac{c_0}{e^{2s}+d_0}
 +E(s)\left[(p_0^2+4/9)M+2p_0 C_y+C_{yy}\right].
$$

Indeed the second derivative of the fraction is $4c_0 e^{2s}(e^{2s}-d_0)/(e^{2s}+d_0)^3$, and the rest follows by the product rule. Recursive bisection and the same chord estimate now give positivity on the entire real line.

### Replay

The 96-bit Arb run verified 13,906 ratio intervals and checked 741,385 inner intervals, including work during refinement. A second run at 192 bits used the larger amplitude domain $[-4,6]$ and inflated both interpolation errors by $4/3$. It verified 13,942 ratio intervals and checked 886,061 inner intervals. Both runs use the same mathematical reduction and arithmetic library. The certificate is independent of the numerical optimizer. No part of this verification requires trusting a sampled extremum.

## Why a further ingredient is needed for exact 2

The following obstruction concerns this scalar proof criterion. It says nothing against the original conjecture. Even allowing any continuous real even positive-definite function $F$ of two variables in place of the kernel above cannot give $L=1$ by (3). Use the two arguments $(\log r,\log(rz))$. In fact $rz=\sqrt{y_a/y_b}$, so these arguments arise as differences of the two coordinates $(\log a,-\frac12\log y_a)$ on positive indices.

The obstruction permits a smaller budget $0\le h\le m\le 2$ and a nonnegative measurable discount $\delta(r)$ with finite integral over $[1,\infty)$. In particular finite Gaussian log windows divided by $\sqrt{r(r+1)}$ qualify. Assume $h$ is measurable. The generalized criterion at $L=1$ asks for nonnegative factors satisfying
$$
\sqrt{(h(r)+m(1/r)z^2-4Fz)
\left[m(r+1)-h(r+1)+
\frac{m(1+1/r)-h(1+1/r)}{r^3 z^2}\right]}
\ \ge\ \frac{1+1/r+1/r^2}{\sqrt{1+1/r}}-\delta(r)
$$
for every $r>1,z>0$. The right side is at least $1+1/(2r)-\delta(r)$ by squaring the two terms before the subtraction. Replacing the geometric mean by its arithmetic upper bound and using $m\le 2$ gives
$$
h(r)-h(r+1)\ge 1/r+4zF-2z^2-2/(r^3z^2)-2\delta(r).
$$

Choose $0<\epsilon<1$, $z=r^{-1+\epsilon}$. Multiply by the decreasing weight $p_T(r)=r^{-\epsilon}(1-\log(r)/T)_+$ for $T>0$ and integrate in $dr$ from 1 to infinity. The left side is at most $\int_1^2 h(r)p_T(r)\,dr\le2$ by shifting the second integral. On the right the Fourier term is nonnegative because
$$
\int_1^\infty p_T(r) z F(\log r,\epsilon\log r)\,dr
=\int_0^T(1-t/T)F(t,\epsilon t)\,dt
=\frac1{2T}\int_0^T\int_0^T F(s-t,\epsilon(s-t))\,ds\,dt\ge0.
$$
The last inequality follows by approximating the double integral by quadratic forms on a uniform grid. Drop this nonnegative term and let $T\to\infty$ in the remaining integrals. Each converges absolutely for the chosen $\epsilon$, so
$$
2\ge\frac1\epsilon-\frac2{1-\epsilon}-\frac2{3\epsilon}-2\int_1^\infty \delta(r)\,dr.
$$
As $\epsilon\downarrow0$ the right side diverges. This rules out exact 2 in this class.

## A route that uses several shifts together

The preceding obstruction identifies the limitation of testing each pair in isolation. [The harmonic note](Harmonic/HARMONIC.md) gives a concrete estimate that uses all the shifts together. Write $J=\sum y_a y_b y_{a+b}$. The angular average of the cube of a polynomial in positive Fourier modes vanishes. Together with the weighted Dirichlet integral in that note, this gives

$$
 \sum_{a,b}\left(\frac{2b}{a+2b}\right)^2 y_a y_b^2
 \ \ge\ \frac{8}{9\sqrt3}\,J.
$$

The coefficient is approximately $0.5132$. The next target in that argument is to control the rest of $J$ by a positive kernel and a sum of squares. More precisely, for $r=b/a$ let

$$
 H_*(r)=2r-r\sqrt{\frac r{r+1}}-\sqrt{r(r-1)_+}
                -\frac{4r^2}{(1+2r)^2}.
$$

It would suffice to prove

$$
 \sum_{a,b} H_*(b/a)y_a y_b^2+
 \sum_{a,b} x_a\sqrt{\frac b{a+b}}(v_b-v_{a+b})^2
 \ \ge\ \left(1-\frac{8}{9\sqrt3}\right)J.
$$

This sufficient condition fails for sufficiently long truncations of $x_n=n^{-5/3}$. The [critical-power argument](Critical/PROOF.md) proves the factor 2 for those same examples and identifies the logarithmic loss in the displayed test. A proof for general sequences would have to recover that cancellation or bypass the test. The mixed-prefix identity in that note gives one direct way of tracking the cancellation.
