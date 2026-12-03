# From expanding periodic boxes to whole-space regularity

Fix $d\ge3$, $\nu>0$ and a solenoidal Schwartz datum $a$ on $\mathbb R^d$.
Write $Q_L=(-L/2,L/2]^d$. For $L\ge16$ set $R=L/16$. Choose the compact
solenoidal datum $b_R$ below and let $v_L$ be the physical periodic solution
with datum $b_R|_{Q_L}$ and period $L$. Use ordinary Lebesgue measure in
physical coordinates. All constants in the comparison may depend on $a,d,\nu$
and the time window.

**Finite-window criterion.** The whole-space solution for $a$ is global
exactly when, on each finite horizon $H>0$, there are arbitrarily large
boxes with periodic solutions smooth past $H$ and with a common bound on
\[
  \int_0^H \left(\int_{|x|\le L/16}|v_L(t,x)|^{2d}\,dx\right)^{2/d}\,dt .
\]
The bound and the subsequence may depend on $a,H$. On an arbitrary dimension
where $B_d$ holds, smoothness of every individual periodic solution follows
by dilation to the unit torus. Deriving the common action bound from $B_d$
is the outstanding step for this route to $B_d\Rightarrow A_d$.

## Native periodic data and the heat term

The cutoff construction applies a smooth radial bump to a skew potential
whose divergence recovers $a$. For each $R\ge1$ it produces $b_R$ supported
on $|x|\le6R$, equal to $a$ on $|x|<3R$, with
$\|b_R-a\|_\infty\le C_a/(3R)$. The unit-torus field is $L b_R(Ly)$ in
the centered cell. It is smooth, solenoidal and has mean zero. Its physical
lift agrees with $a$ on $|x|\le2R$. With a common bound $M$ on the two data,
the error between their linear heat evolutions on $|x|\le R$ is at most
$2M\,2^{d/2}\exp(-R^2/(8\nu t))$ for every $t>0$. These assertions, the
Gaussian multiplier, and its reciprocal-lattice samples for compact data
are Lean theorems. [Compact solenoidal approximation](PriorityBase/SchwartzApproximation.lean),
[Gaussian comparison](PriorityBase/StokesPeriodization.lean),
[admissibility and initial mismatch on the full cell](PriorityBase/ExpandingData.lean).

## Nonlinear comparison up to a smooth time

Let $u$ be the classical finite-energy whole-space solution, let $T_*$ be
its maximal time, and take $0<H<T_*$. The following argument in the classical
mild formulation gives
\[
  \sup_{0\le t\le H}\|v_L(t)-u(t)\|_{L^\infty(Q_L)}
       \le C_{a,H,\nu,d} L^{-1}
\]
for all sufficiently large $L$. In particular these periodic solutions
exist through $H$. The constant may diverge as $H$ approaches $T_*$.
Robinson proves a related expanding-domain comparison in three dimensions
using $H^1$ estimates and compactly supported velocity or vorticity.
[Robinson, *Using periodic boundary conditions to approximate the Navier–Stokes equations on* $\mathbb R^3$](https://arxiv.org/abs/2008.04725).

1. **Spatial decay on the fixed window.** Put $w(x)=(1+|x|)^{d+1}$ and
   $w_J=\min(w,J)$ for $J\ge1$. The smooth Sobolev solution has bounded
   velocity and kinetic energy on $[0,H]$. The heat evolution of $a$ has
   bounded $w$-weighted supremum there by the Gaussian moment bound and
   $w(x)\le w(y)w(x-y)$. For the nonlinear mild term use the kernel $K_h$
   of $e^{h\Delta}\mathbb P\operatorname{div}$. It satisfies
   $|K_h(z)|\le C_d(\sqrt h+|z|)^{-d-1}$ and
   $\|K_h\|_1\le C_d h^{-1/2}$. For $|x|\ge1$, the part with
   $|y|<|x|/2$ is bounded, after weighting by $w_J(x)$, by the energy
   times $C_d$. On the rest $w_J(x)\le 2^{d+1}w_J(y)$, so the weighted
   convolution is bounded by
   $C_d(\nu(t-s))^{-1/2}\|u(s)\|_\infty\|w_Ju(s)\|_\infty$.
   For $|x|<1$ the same latter estimate holds for the whole convolution.
   Integrating in time gives a Volterra inequality with constants
   independent of $J$. Iteration on time intervals where the integral of
   the kernel is sufficiently small, followed by $J\to\infty$, gives
   $A_H=\sup_{t\le H,x} w(x)|u(t,x)|<\infty$.
   [Maekawa and Terasawa, Lemma 3.1](https://eprints.lib.hokudai.ac.jp/repo/huscap/all/69549/).

2. **Interaction between copies.** Set $P_L f(x)=\sum_{m\in\mathbb Z^d}f(x+Lm)$.
   On $Q_L$, $\|P_Lu-u\|_\infty\le q A_H$, where $q=C_d L^{-d-1}$.
   Indeed the noncentral terms are dominated by a summable multiple of
   $(1+|m|_1)^{-d-1}$. Applying this estimate to each velocity component
   and its product gives
   \[
     |(P_Lu_i)(P_Lu_j)-P_L(u_i u_j)|\le (3+q)q A_H^2 .
   \]
   Lean proves absolute summability, periodicity, the pointwise inequality
   and its integral against any integrable spacetime kernel supported on
   the time window and centered cell. [Lattice stress estimates](PriorityBase/LatticeStress.lean).

3. **Stability of the actual periodic solutions.** Folding the Euclidean
   mild equation onto $Q_L$ gives the periodic linear term with datum
   $P_La$ and the folded nonlinear term with stress $P_L(u\otimes u)$.
   The decompositions into cells and changes of summation order are
   absolutely integrable because the folded absolute stress is bounded by the
   spatial tail estimate, and the folded absolute kernel has cell integral
   at most $\|K_{\nu(t-s)}\|_1$. Its Fourier coefficients are the Euclidean
   multiplier at reciprocal lattice points with the cell-volume normalization,
   hence convolution with the folded kernel is the physical periodic projected
   derivative. The zero Fourier mode of the derivative vanishes. The quadratic
   defect contributes at most $C_d(3+q)q A_H^2\sqrt{H/\nu}$ to the mild
   equation, uniformly in $L$. The initial mismatch between $b_R$ and
   $P_La$ is at most $C_a/(3R)+qA_0$ on $Q_L$ and heat convolution has
   norm at most one. For $D(t)=\|v_L(t)-P_Lu(t)\|_\infty$, on the interval
   where $D\le1$ the difference of the two mild equations consequently gives
   \[
     D(t)\le C_{a,H,\nu,d}L^{-1}
          + C_{a,H,\nu,d}\int_0^t(t-s)^{-1/2}D(s)\,ds .
   \]
   The second constant uses $\|P_Lu\|_\infty\le(1+q)A_H$. Iteration gives
   $D(t)\le C'_{a,H,\nu,d}/L$ on the bootstrap interval. For large $L$
   this stays below $1/2$. Bounded-velocity local existence and continuation
   hold on the physical torus by the same folded $L^1$ kernel estimate.
   Taking a slightly larger smooth window if needed gives existence past $H$.
   Adding $\|P_Lu-u\|_\infty$ gives the stated error.

## The terminal-time test

If $u$ is global, apply the comparison on any fixed window. The
$L^{2d}(Q_L)$ norm of its velocity error is at most
$L^{1/2}C_{a,H,\nu,d}/L$. The $L^{2d}(\mathbb R^d)$ norm of $u$ is
bounded there by energy and the velocity supremum. The asserted uniform
interior action bound follows.

Conversely, suppose $T_*<\infty$, and take successful boxes for any
$H>T_*$. On every strictly preterminal window the same periodic solutions
converge to $u$ pointwise by the comparison and classical uniqueness.
Their restrictions to the growing interior balls, extended by zero,
converge at every fixed position and preterminal time. Spatial Fatou,
monotonicity and continuity of the positive power $2/d$, then temporal
Fatou give
\[
  \int_0^{T_*}\|u(t)\|_{2d}^4\,dt
   \le \liminf_{L\to\infty}
       \int_0^H\|v_L(t)\|_{L^{2d}(B_{L/16})}^4\,dt
\]
along the chosen sequence. The terminal Serrin criterion makes the left
side infinite. In Lean this argument uses the native maximal-front and
terminal-estimate inputs. It also permits convergence almost everywhere in
space at each preterminal time. The projected mild equation, weighted decay,
and smooth-window bootstrap in steps 1 and 3 above are analytical arguments
in this note. The Lean continuation theorem takes preterminal convergence
as an explicit hypothesis. [Native continuation and action tests](PriorityBase/ExpandingWindow.lean).

The native theorem `nseA_of_unit_box_actions` selects admissible data at the
concrete radii $R_n=n+1$ and side lengths $L_n=16R_n$. Its hypotheses are
preterminal convergence and a finite action liminf for this single family.
[Fixed-family transfer](PriorityBase/ExpandingData.lean).

The physical action equals the unit-coordinate action on
$[0,H/L^2)\times B_{1/16}$ with no prefactor. At a fixed time the fourth
power of the physical $L^{2d}$ norm contributes $L^{-2}$, which cancels
the time Jacobian. Lean verifies the equality also for infinite actions.
Smooth solvability on a fixed torus provides a finite action for each
rescaled datum individually. The family of unit-torus data $L b_R(Ly)$
can concentrate. Even for a fixed nonzero compact datum in $d=3$, its
rescaled gradient has $L^2$ norm growing as $L^{1/2}$, so a qualitative
bound depending on the unit-torus $H^1$ norm supplies no common constant
by this calculation. [Exact scaling](PriorityBase/BoxActionScaling.lean),
[Tao, *A quantitative formulation of the global regularity problem for the periodic Navier–Stokes equation*](https://arxiv.org/abs/0710.1604).
