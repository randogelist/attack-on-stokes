# A first singular parameter for periodic ascent from three to four dimensions

Fix viscosity $\nu>0$ on the unit torus with normalized Haar measure. Assume
$\mathrm{NSE}_B(3,\nu)$. For a smooth solenoidal mean-zero datum $a$ on
$\mathbb T^4$, let $\bar a$ be its average over the fourth coordinate, extended
back to the four-torus. Set $a_s=\bar a+s(a-\bar a)$ for $0\le s\le1$ and
$B=\|\nabla(a-\bar a)\|_2$. At $s=0$ the first three components solve 3D NSE
and the fourth solves scalar advection–diffusion with that smooth drift.
Thus the reference solution is global. If $B=0$ this already covers $a$.

## A common horizon and an explicit parameter radius

All constants below are fixed by the unit four-torus. A smooth mean-zero flow
$U$ obeys
\[
\tfrac12(\|\nabla U\|_2^2)' +\nu\|\Delta U\|_2^2
\le C\|\nabla U\|_2\|\Delta U\|_2^2.
\]
This follows by testing with $-\Delta U$ and using
$\|U\|_4\lesssim\|\nabla U\|_2$ and $\|\nabla U\|_4\lesssim\|\Delta U\|_2$.
Choose $C$ large enough for the self-interaction estimate below as well, and
set $\delta=\nu/(4C)$. Entering $\|\nabla U\|_2<2\delta$ gives global continuation.
Absorption gives $L^\infty_t\dot H^1\cap L^2_t\dot H^2$ up to any finite maximal
time. Interpolation gives $L^4_tL^8_x$, a Serrin continuation class in dimension
four. We use classical local well-posedness for smooth periodic data and the
non-endpoint continuation criterion. [Serrin, 1962](https://doi.org/10.1007/BF00253344)

Put $E=\|a\|_2^2$. Averaging is an orthogonal projection, so $\|a_s\|_2^2\le E$.
Take any $H>E/(2\nu\delta^2)$. The energy identity gives every global flow $U_s$
on the path a time $t_s\le H$ with $\|\nabla U_s(t_s)\|_2<\delta$.

For a regular center $s$, set $V=U_s$ and $W=U_t-V$, with $t$ a neighboring
**parameter**. On their common lifespan write $X=\|\nabla W\|_2$ and
$Z=\|\Delta W\|_2$. The transport of $W$ by $V$ contributes at most
$C\|\nabla V\|_4\|\nabla W\|_{8/3}^2$ after integration by parts.
The transport of $V$ by $W$ contributes at most $\|W\|_4\|\nabla V\|_4 Z$.
Since $\|\nabla W\|_{8/3}^2\le\|\nabla W\|_2\|\nabla W\|_4$,
the two estimates give
\[
\tfrac12 (X^2)' +\nu Z^2
 \le C X Z^2+C_1\|\Delta V\|_2 X Z.
\]
As long as $X<\delta$, Young's inequality absorbs one half of the viscous
term. Grönwall and a first-crossing argument keep $X<\delta$ through $t_s$
provided that
\[
 |t-s|< r e^{-A(s)},\qquad
 r=\delta/B,\qquad A(s)=\frac{C_1^2}{\nu}\int_0^H\|\Delta U_s\|_2^2\,d\tau.
\]
Indeed $X(0)=B|t-s|$, and the bound controls both $\sup X^2$ and $\int Z^2$.
This also gives continuation whenever the neighboring solution has a putative
maximal time at or before $t_s$. At $t_s$, its gradient norm is below $2\delta$.
The action involves only the globally regular center and the same finite $H$
for all parameters.

## What a first failure would require

If $a_1$ fails, the regularity radius gives a first bad parameter $b\in(0,1]$.
For **every** $s<b$ on the path,
\[
 A(s)\ \ge\ \log\!\frac{r}{b-s}.
\]
Otherwise the step from $s$ would include $b$. In particular a bounded-action
sequence approaching each candidate $b$ from the regular side would suffice
for ascent. No such bound follows here for arbitrary transverse dependence.

Let $P_{\le K}$ retain angular wavenumbers $2\pi|k|\le K$. Parseval and the
energy identity give
\[
 \nu^{-1}\int_0^H\|\Delta P_{\le K}U_s\|_2^2\,d\tau
 \le K^2 E/(2\nu^2).
\]
Subtracting this from $A(s)/C_1^2$ gives a lower bound for the complementary
action. For positive $L=\log(r/(b-s))$ and $E>0$, take $K^2=\nu^2 L/(C_1^2 E)$.
At least $L/(2C_1^2)$ of the viscosity-normalized action must then occur above
$K$, which tends to infinity as $s$ approaches $b$.

The enstrophy identity also isolates the source of the growth for smooth fields.
Write $\mathcal P(U)=-\sum_{ijk}\int\partial_kU_j\,\partial_jU_i\,\partial_kU_i$.
Then $\int_0^H\mathcal P(U_s)\ge\nu\int_0^H\|\Delta U_s\|_2^2
-\|\nabla a_s\|_2^2/2$. For $Q=P_{>K}U_s$ and $K\ge1$, expand the trilinear
difference $\mathcal P(U_s)-\mathcal P(Q)$ so each term contains a low derivative.
Cauchy–Schwarz on the lattice and the energy inequality give
\[
 \int_0^H|\mathcal P(U_s)-\mathcal P(Q)|\,d\tau
 \le C K^3 E^{3/2}/\nu .
\]
Here $\|\nabla P_{\le K}U_s\|_\infty\le C K^3\|U_s\|_2$ in four dimensions,
and the two other gradient factors are bounded in $L^2_x$ by $\|\nabla U_s\|_2$.
The initial gradient norms are uniformly bounded on the path. Taking
$K=\eta L^{1/3}$ with $\eta>0$ sufficiently small depending on $E,\nu,C_1$ and
the torus constants therefore forces **positive signed** $\int_0^H\mathcal P(Q)$
of order at least $\nu^2 L$ as $s\uparrow b$. All three factors here have
frequency above $K$. Their directions are unrestricted.

## Lean coverage

- [EnstrophyBootstrap](PriorityBase/EnstrophyBootstrap.lean) proves the scalar first-crossing and cumulative dissipation estimate given the differential inequality on a closed window.
- [CriticalPath](PriorityBase/CriticalPath.lean) proves the first bad parameter, its logarithmic bound, and the bounded-sequence criterion for the native four-dimensional regularity predicate given the parameter radius.
- [LowModeAction](PriorityBase/LowModeAction.lean) bounds the time-integrated low-frequency squared Laplacian of the actual periodic Galerkin tower directly by its kinetic energy drop, uniformly in horizon and cutoff. Its complementary bound uses the actual sum over modes with angular frequency strictly above the threshold.

The derivation of the radius from the four-dimensional physical equation, the
Serrin continuation step, and the signed production estimate above are analytical
arguments. Ruling out the required growth on the regular part of every path
remains the missing mathematical estimate for this approach.
