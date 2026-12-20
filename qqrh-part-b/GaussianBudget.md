# GaussianBudget for the frozen integer score

This note proves the real-variable input to
`QQRHPrimeRootArithmetic.PartB.partB_of_budget` on paper. The draft
`gaussianBudget_proof` uses the explicit estimates below. Native checking is pending.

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

## Explicit estimates in the PreLean source

The source uses a fixed numerical bound for the square-root term. Write
$r=e^{-N/8}$ and let $W_z$ denote $W$ with center $z$. Take $t\ge64$,
$N\ge1024$ and $2N\le c\le3N$. With $d=(v-y)/(2t)$ and $k=td^2/2$,
we have $32d^2\le k$ and $W_y=e^kH$. The identity
\[
8\left(\frac58(1+32d^2)-\frac12-|d|\right)
  =(4|d|-1)^2+144d^2
\]
gives $|D|\le(5/8)W_y$ by $1+k\le e^k$.

For $v\le a$ or $v\ge c$ and $0\le s\le 2t$, separation by at least
$N/3$ gives $(v-y-s)^2/(8t)\ge 7N/8$. Completing the square yields
$e^{v/2}W_y(v)\le r$ and $e^{v/2}H(v)\le r W_{y+t}(v)$ there.
Integration by parts on $[T,X]$ gives a bound of $4r$ for the first term
of $J$. The two endpoints cost at most $r$ each and the omitted mass
costs at most $\sqrt{2}\,r$. As $\log 4\le 2$, the next two terms are
at most $2r$ and $2Nr$, respectively.

For $a\le v\le c$, we have $e^{-v/2}\le r$ and
\[
 e^{v/2-a}W_y(v)=e^{y/2+t/2-a}W_{y+2t}(v)\le rW_{y+2t}(v).
\]
The last integral then has integrand in logarithmic coordinates bounded by
\[
 16AN^2rW_{y+2t}(v)+\left(A(3N+|S|)r+\frac54\right)W_y(v).
\]
Each $W_z$ integrates to $\sqrt2\le3/2$. Adding all four bounds gives
\[
 J\le 2+\left[6+2N+A(64N^2+8N+2|S|)\right]r.
\]
Put $C=8+A(72+2|S|)$. Choose an integer $m_0$ at least
$\max\{1024,2\cdot40^8,24^3C\}$. For $m\ge m_0$, the cutoff
$T=e^{2N/3}$ satisfies $40^8\le T\le X$. The bracket above is at most
$CN^2\le (N/24)^3\le e^{N/8}$. This proves $J\le3$ with one index
for every admissible width and both shifts.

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
