# GaussianBudget for the frozen integer score

This is a paper proof of the remaining real-variable input to
`QQRHPrimeRootArithmetic.PartB.partB_of_budget`. Its Lean formalization is pending.

## Parameters and budget

Fix constants $A>0$ and $S\in\mathbb R$. Write $N=m^2$, $X=2^{4N}$,
$y=N+u$ with $0\le u\le1/8$, and $t=h^2/4+1/8$ with $m\le t\le N/63$
as in §04. Put $E=e^{y/2+t/4}$, $a=2N/3$, $T=e^a$, and $c=\log X$.
For all sufficiently large $m$ we have $40^8\le T\le X$.

Define
\[
H(v)=\frac{e^{-(v-y)^2/(4t)}}{\sqrt{4\pi t}},\quad
f(x)=x^{-1/2} H(\log x),\quad D(v)=H'(v)-H(v)/2.
\]
We must bound the following expression by 3 uniformly in both shifts and
all admissible widths for large $m$.
\[
\begin{aligned}
J={}&\left| E+\int_T^X x f'(x)\,dx\right|
 +(\log 4)X f(X)+(\log 4)\int_1^T x|f'(x)|\,dx\\
 &+\int_T^X |f'(x)|\left[A\left(\frac{x\log^2(xT)}{T}+\log x+S\right)+2\sqrt{x}\right]dx.
\end{aligned}
\]
The term $S$ can be replaced by $|S|$ throughout an upper bound.

## Change of variable and tails

Under $x=e^v$ we have $f'(e^v)e^v=e^{-v/2}D(v)$. The identities
$\int_{\mathbb R} H=1$ and $\int_{\mathbb R} e^{v/2}H(v)\,dv=E$
follow from the real Gaussian integral and completing the square.
Integration by parts gives
\[
\int_{\mathbb R} e^{v/2}D(v)\,dv=-E,
\]
because $e^{v/2}H(v)$ vanishes at both ends.

To bound the removed parts, let $q=(v-y)/(2\sqrt t)$ and
$W(v)=e^{-q^2/2}/\sqrt{4\pi t}$. We have
$|q|\le1+q^2/2\le e^{q^2/2}$ and $t\ge1$. Consequently
\[
 |D|\le H/2+W/\sqrt t\le2W,\qquad
 \int W=\sqrt 2,\qquad \int |D|\le1/2+\sqrt{2/t}.
\]
Completing the square again gives
\[
 e^{v/2} W(v)=\frac{e^{y/2+t/2}}{\sqrt{4\pi t}}
           e^{-(v-y-2t)^2/(8t)}.
\]
The center $y+2t$ lies at distance at least $N/3$ from each endpoint
of $[a,c]$ since $c=4N\log 2$, $y\le N+1/8$, and $t\le N/63$.
For the normalized Gaussian on the right, either tail at distance $r$
has mass at most $e^{-r^2/(8t)}$. Indeed, substitute $r+w$ for the
distance, $w\ge0$, and bound $(r+w)^2$ below by $r^2+w^2$.
The same exponential bounds its density up to the displayed prefactor.

Thus the sum of the two removed integrals of $e^{v/2}|D|$ and the
boundary term $e^{c/2}H(c)$ is bounded by an absolute constant times
\[
 e^{y/2+t/2-N^2/(72t)}
 \le e^{1/16+N(1/2+1/126-7/8)}.
\]
This tends to zero uniformly. It bounds the first three terms of $J$
up to constant factors by the full-line identity and $[0,a]\subset(-\infty,a]$.

## Remaining integral

For $a\le v\le c$ we have $v+a\le4N$ and $v\le3N$.
The contribution proportional to $A$ is at most
\[
 A\left[32\sqrt2\,N^2 e^{y/2+t/2-2N/3}
 +(3N+|S|)e^{-N/3}\left(1/2+\sqrt{2/t}\right)\right].
\]
The first term uses $\int e^{v/2}|D|\le2\sqrt2\,e^{y/2+t/2}$.
Both terms go to zero uniformly, since $1/2+1/126<2/3$.
The final contribution, from $2\sqrt{x}$, is at most
$2\int |D|\le1+2\sqrt{2/m}$. We have proved $J\le1+o(1)$
with constants depending at most on $A$ and $S$. This proves the
required eventual bound $J\le3$.

## Use of this bound

The Abel identity applies the estimate after separating the finite zero
sum on $[T,X]$. Its integral has a uniform bound $C/\sqrt t$ by the
primitive and variation argument, hence is at most $1/4$ eventually.
Adding the subtracted $1/2$ gives $|{\rm raw}|\le3+1/2+1/4=15/4$.
The full rounding cost is at most $1/32$, so both integer samples are
strictly below $4S_m$ in absolute value. Here $S_m=2^{4m^2+6}$ is the
integer scale and is independent of the constant $S$ above.

The equality case at the first positive threshold would matter. The
strict bound avoids it. Thus the original score is eventually zero.
The use of the compact arithmetic theorem occurs in the uniform zero
primitive and the RH side of the frozen equivalence. This real-variable
calculation alone has no such consequence.
