# A harmonic extension criterion for Peng's factor 2

Take any finitely supported nonnegative real sequence $x_n$ on positive integers. Put $y_n=n x_n$, $A=\sum x_n$, $E=\sum n y_n^2$ and let $C$ denote Peng's cubic convolution. In all sums below $a,b\ge1$ and $c=a+b$. Write
$$
  D=2AE-C,\qquad J=\sum_{a,b} y_a y_b y_c,\qquad
  L=\int_0^{2\pi}\Big|\sum_{n\ge1} y_n e^{in\theta}\Big|^3 \frac{d\theta}{2\pi}.
$$
The following is a sufficient condition for the sharp factor. The unrestricted problem remains open in this approach.

## The criterion

For any $\kappa>0$ define
$$
 P_\kappa(r)=\frac{2r-4\kappa r^2\exp(-(1+2r)/\kappa)}{(1+2r)^2},\qquad
 W_\kappa(a,b)=\kappa\frac{b}{c}\exp\left(-\frac{2c}{\kappa a}\right).
$$
Then
$$
 \boxed{
 D\ \ge\ \frac{4(1+\kappa)}9 L-(1+\kappa/2)J
   +\sum_{a,b}P_\kappa(b/a)y_a y_b^2
   +\sum_{a,b} W_\kappa(a,b)y_a y_b y_c.}
 \tag{1}
$$
At $\kappa=2$ both kernels are nonnegative. Indeed the maximum of
$4r\exp(-(1+2r)/2)$ on $r>0$ is $4e^{-3/2}<1$, as follows by differentiation and the first four terms of the exponential series. In particular
$$
 J\le\frac{2}{3}L\quad\Longrightarrow\quad C\le2AE.
$$
The stronger criterion in (1) keeps both positive remainders. For a finite sum test with no Fourier integral one may replace $L$ by $(\sum_n y_n^2)^{3/2}$ via the power mean inequality and orthogonality.

## Exact identity

Use the harmonic extension for $t>0$
$$
 u(t,\theta)=A-\sum_n x_n e^{-nt}\cos(n\theta),\qquad
 g(t,\theta)=\sum_n y_n e^{-nt+in\theta},\qquad
 v=\operatorname{Re}g=u_t .
$$
Write $\langle\cdot\rangle$ for normalized angular integration and $\int$ without limits for integration over $0<t<\infty$ with this angular average. The desired factor is equivalent to the sign of a local integral
$$
 D=4\int (u-2tv)|g_t|^2. \tag{2}
$$
Indeed $\langle \cos(a\theta)|g_t|^2\rangle
=\sum_b bc\,y_b y_c e^{-(b+c)t}$. Hence
$$
 4\int u|g_t|^2=2AE-\sum_{a,b}\frac{2b}{a} y_a y_b y_c,\qquad
 8\int tv|g_t|^2=\sum_{a,b}\frac{2b}{c} y_a y_b y_c=J .
$$
The last equality uses symmetry in $a,b$. Since
$C=\sum_{a,b}(2b/a+1)y_a y_b y_c$ by the same symmetry, this proves (2).

## Proof of (1)

The Cauchy-Riemann equations give $\Delta |g|^3=9|g||g_t|^2$, also at zeros by continuity. Integrate with weight $t$, use periodicity and integrate twice by parts in $t$. All terms at infinity vanish exponentially. This yields
$$
  9\int t |g||g_t|^2=L.
$$
Let $M(t)=g(t,0)=\sum y_n e^{-nt}$. Since $M\ge |g|$ the following identity is useful, with $s=at$ in each summand
$$
 \begin{split}
 u={}&t[(1+\kappa)|g|-\kappa v]
 +(1+\kappa)t(M-|g|) \\
 &+\sum_a x_a [1-(1+s)e^{-s}]
 +\sum_a x_a (1-\kappa s)e^{-s}(1-\cos(a\theta)).
 \end{split}
$$
Multiply by $4|g_t|^2$ and integrate. The first term contributes $4(1+\kappa)L/9-\kappa J/2$ and the second is nonnegative. The third gives
$\sum_{a,b} 2r(1+2r)^{-2} y_a y_b^2$ with $r=b/a$. In the last term keep only $s>1/\kappa$, discarding a nonnegative integrand. The part independent of $\cos(a\theta)$ contributes
$-\sum_{a,b} 4\kappa r^2(1+2r)^{-2}e^{-(1+2r)/\kappa}y_a y_b^2$.
The remaining cosine term contributes exactly
$\sum_{a,b} W_\kappa(a,b)y_a y_b y_c$ by the angular formula above. Both evaluations use
$$
 \int_{1/(\kappa a)}^\infty (\kappa a t-1)e^{-qt}\,dt
  =\frac{\kappa a}{q^2}\exp(-q/(\kappa a))
$$
with $q=a+2b$ and $q=2c$, respectively. Subtract $J$ as in (2) to finish.

## What remains

The difference between $D$ and the right hand side of (1) is exactly
$$
  4(1+\kappa)\int t(M-|g|)|g_t|^2
  +4\int \sum_a x_a (1-\kappa a t)_+e^{-at}(1-\cos(a\theta))|g_t|^2 .
$$
Both terms measure cancellations across frequencies. In particular
$$
 M-|g|\ \ge\ \frac{1}{2M}\sum_{a,b} y_a y_b e^{-(a+b)t}
       (1-\cos((a-b)\theta))
$$
for nonzero input by factoring $M^2-|g|^2$. The angular average of this expression against $|g_t|^2$ controls translation differences at *differences* of two shifts. Retaining those terms may be important for a universal bound.

For instance an exploratory FFT on $x_n=n^{-3/2}$ up to $512$ gives $J/L\approx0.809$ and a right hand side of (1) at $\kappa=2$ around $-0.139J$, while $D\approx0.495J$. This shows the scale of the missing estimate numerically. These numbers are indicative and play no role in the proof.

## A finite criterion with no Fourier integral

The following different use of the harmonic estimate captures examples missed by (1). Set
$$
  q(r)=\frac{4r^2}{(1+2r)^2},\qquad
  H(r)=2r-r\sqrt{\frac r{r+1}}-\sqrt{r(r-1)_+}-q(r),\qquad
  \rho=1-\frac{8}{9\sqrt3}<0.487.
$$
Write $F=\sum_{a,b} H(b/a)y_a y_b^2$ and $v_n=\sqrt n\, y_n$ (here $v_n$ denotes a sequence). Then
$$
 \boxed{
 D\ \ge\ F-\rho J+
   \sum_{a,b}x_a\sqrt{\frac{b}{a+b}}(v_b-v_{a+b})^2.}
 \tag{3}
$$
In particular $F\ge\rho J$ by itself is sufficient for the sharp factor. The coefficient $H$ is strictly positive. For $r\le1$ use $q(r)\le r/2$ and $r\sqrt{r/(r+1)}\le r$. For $r\ge1$ put $s=1/r$. Taylor's theorem gives $(1+s)^{-1/2}\le1-s/2+3s^2/8$ and $\sqrt{1-s}\le1-s/2-s^2/8$, with the latter continuous at $s=1$. Hence $H(r)\ge1-1/(4r)-q(r)\ge11/(36r)$ since $r(1-q(r))\ge5/9$.

For the proof first note the exact chain
$$
 \sum_{a,b} q(b/a)y_a y_b^2=4\int tM|g_t|^2
   \ \ge\ \frac49 L\ \ge\ \frac{8}{9\sqrt3}J .
$$
The first inequality follows from the harmonic identity above. For the second, the angular average of $g(0,\theta)^3$ is zero and $\langle |g(0,\theta)|^2\operatorname{Re}g(0,\theta)\rangle=J$. For any complex $z$,
$$
 |z|^2\operatorname{Re}z-\tfrac16\operatorname{Re}(z^3)
 \le \tfrac{\sqrt3}{2}|z|^3 .
$$
This follows by maximizing $3s/2-2s^3/3$ for $-1\le s\le1$. Expand the square in (3). Its negative cross term sums to $J-C$, while the two diagonal terms contribute
$\sum_{a,b} (r\sqrt{r/(r+1)}+\sqrt{r(r-1)_+})y_a y_b^2$ with $r=b/a$. Combining with the chain proves (3).

### Integer checks on the critical plateau

On the truncated sequence $x_n=n^{-3/2}$ up to $N$, the accompanying **plateau.py** verifies the simpler test $F\ge\rho J$ by integer arithmetic. For $N=512$ it gives $F/J\ge0.5317642$, and for $N=4096$ it gives $F/J\ge0.4951929$. The latter implies $C\le2AE-0.0081929J$ there. These are individual tests of this method on a known type of near-extremal input. They do not prove anything for all truncations or arbitrary inputs.

The checker uses $m=10^{10}$ and the lower and upper integers $Y_a=\lfloor m/\sqrt a\rfloor$ and $Y_a+1$. It rounds each subtracted term in $maH(b/a)$ upwards, obtaining a nonnegative integer $h_{ab}$. Consequently $\sum\lfloor Y_a h_{ab}/(ab)\rfloor\le m^2F$, and $\sum_{a+b\le N}(Y_a+1)(Y_b+1)(Y_{a+b}+1)\ge m^3J$. The comparison uses those two integers directly.
