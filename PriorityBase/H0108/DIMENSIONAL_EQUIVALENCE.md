# H0108 in arbitrary dimension

Write $A_d$ for smooth-data solvability on $\mathbb R^d$ in the package's
Schwartz class and $B_d$ for smooth, solenoidal, mean-zero solvability on
the unit torus. Fix $\nu>0$. The target statements are $A_d\iff B_d$ for
$d\ge3$ and $B_k\iff B_D$ for $3\le k\le D$. Both unrestricted equivalences
still require a transfer estimate.

## Changing the domain at fixed dimension

For each target datum and integer horizon, choose an opposite-domain datum
and a finite observation horizon. Compare the target's actual cutoff peak
at index $N$ to the source peak at index $M$. A finite affine bound
$P_{\rm target}(N)\le C P_{\rm source}(M)+E$ along pairs with both indices
arbitrarily large suffices. The constants, datum and source horizon can
depend on the target datum and horizon. Under the native maximal-front,
estimate and approximation packages, smoothness of the source on its window
gives an eventual uniform bound. The comparison then gives finite target
peak liminf. Doing this in both directions proves $A_d\iff B_d$ for that
dimension. The estimates comparing genuinely different flows remain inputs.
There is also an exact characterization. Cap the target peak at its own index,
replacing it by $\min(P_{\rm target}(N),N)$. Then $A_d\iff B_d$ holds exactly
when both capped comparison families exist. If the source is regular, its
uniform envelope eventually lies below the cap. Conversely, if both domains
have a finite-lifetime obstruction, a source window reaching such a lifetime
can dominate any fixed finite cap by a sufficiently large index. This converse
uses the truth of the endpoint statements and supplies no independent bound
between their flows.
[Lean domain comparisons](PriorityBase/AllDimensionalDomain.lean)

The expanding-ball construction now gives an actual comparison family in every
dimension. Its Euclidean Schwartz data agree exactly with each admissible
periodic datum on the inner ball. A single uniform interior velocity bound
for their Euclidean evolutions along arbitrarily large radii on each finite
window would suffice for the whole-space to torus direction. The analytical
characterization, its converse under periodic solvability, and the precise
Lean coverage are recorded in [Domain localization](DOMAIN_LOCALIZATION.md).

For the reverse direction, each Schwartz datum has admissible periodic
approximations on growing boxes. On every strictly preterminal window their
physical velocities converge to the whole-space flow. Finite liminf of their
interior $L^4_tL^{2d}_x$ actions on each horizon suffices for continuation.
The common bound from $B_d$ alone remains open. See the written
smooth-window proof and the scope of the Lean verification in
[Expanding boxes](EXPANDING_BOXES.md).

A concrete difficulty with spatial truncation already appears in the initial
energy. If a Euclidean datum agrees on $[0,L]^d$ with a nonzero unit-periodic
datum $b$, for positive integer $L$ its squared $L^2$ norm is at least
$L^d\|b\|_{L^2(\mathbb T^d)}^2$. Global existence for each individual
truncation gives no uniform global energy cap as $L$ grows. An estimate on
localized observations could still give the required comparison. Tao's
three-dimensional localization theorem uses a forced periodic well-posedness
hypothesis for its whole-space conclusion. [Tao, Analysis & PDE (2013)](https://msp.org/apde/2013/6-1/apde-v6-n1-p02-s.pdf)

## Changing the dimension on the torus

Cylinder lifting gives $B_D\Rightarrow B_k$ unconditionally. For the other
direction, take one adjacent step $d\to D=d+1$ at a time. Fix a finite time
$H>0$. Interpolate linearly between a cylinder lift of admissible $d$-dimensional
data and a target datum on $\mathbb T^D$. Every point of this segment is
admissible. A parameter is successful if its classical solution exists
strictly past $H$. The cost at a successful parameter is
\[
 S_H(u)=\int_0^H\|u(t)\|_{L^{2D}}^4\,dt .
\]
Lean proves it is finite and independent of the chosen classical witness.
It also proves that solutions extending past every finite $H$ glue to a
single global solution by uniqueness of velocity and normalized pressure.
[Finite-window proofs](PriorityBase/PeriodicWindowGluing.lean)

The dimension-dependent stability calculation below gives a parameter
radius $r\exp(-C S_H(u))$. A bounded-cost sequence approaching each potential
first failure from the successful side therefore rules out that failure.
Each horizon and each adjacent dimension can have different constants.
The Lean assembly takes the stability radius and the cofinal bounded-cost
condition as explicit inputs. The general bounded-cost estimate is open.
[Dimensional ascent theorem](PriorityBase/DimensionalAscent.lean)

Lean now gives a quantitative result in the ascent direction. Fix a regular
$k$-dimensional base datum, a finite positive horizon $H$, and any $D=k+r$.
In the native maximal-front and approximation framework there is a positive
radius around its cylinder in the full $D$-dimensional datum space. Every
admissible datum within that radius in inverse-frequency Fourier mass has
lifetime strictly past $H$. This includes perturbations depending on all
added coordinates. The radius depends on the reference and the horizon.
Arbitrary coupled target data may lie outside it.
[Finite-horizon ascent theorem](PriorityBase/CylinderNeighborhood.lean).

Averaged horizontal Fourier modes can also be reconstructed from the measured
history of the transverse frequencies below $m$. For a retained mode $q$,
the error through time $H$ is bounded by
$(D+1)2\pi |q|\,\|a\|_2^2/[2\nu(2\pi m)^2]$, uniformly in the Galerkin cutoff
and $H$. The calculation uses the native projected quadratic term and its
heat propagator. Predicting the retained history from $B_k$ for arbitrary
$D$-dimensional data remains open. [Transverse reconstruction](PriorityBase/TransverseResponse.lean).

### Stability calculation for smooth flows

Put $p=2D$, $W=U-V$, $X=\|W\|_p$, $Y=X^p$, and
$J^2=\int |W|^{p-2}|\nabla W|^2$. The difference tensor consists of
$V\otimes W$, $W\otimes V$ and $W\otimes W$. Its pressure difference is a
sum of double Riesz transforms of these terms, bounded on $L^q$ for $1<q<\infty$.
Take $r_1=p^2/(p-2)$ and $1/q=1/p+1/r_1$.
Testing the difference equation against $|W|^{p-2}W$, integrating by parts,
and applying Hölder gives
\[
 \tfrac1p Y'+\nu J^2
 \le C_D(\|V\|_p+X)\,\|\,|W|^{p/2}\|_{2p/(p-2)} J .
\]
For $F=|W|^{p/2}$ one has $\|F\|_2=Y^{1/2}$ and
$\|\nabla F\|_2\le(p/2)J$. The inhomogeneous torus Sobolev interpolation
inequality at $D/p=1/2$, followed by Young's inequality, gives
\[
 Y'\le C_D\big[\nu+\nu^{-3}(\|V\|_p^4+X^4)\big]Y .
\]
Up to the first time $X$ reaches $\nu$, Grönwall yields
$X(t)\le X(0)\exp(C_D[\nu H+\nu^{-3}S_H(V)])$. The subcritical
$L^p$ bound gives continuation past any finite putative terminal time at
or before $H$. Indeed the short-time Stokes estimate from $L^{p/2}$ to $L^p$
after one derivative is $O_{\nu,D}(t^{-3/4})$, giving local existence time
depending only on the $L^p$ norm. On the segment $X(0)$ is the parameter gap
times the $L^p$ distance of its endpoints. This proves the claimed finite-window
radius analytically. It uses no late-time small-gradient assertion in $D>4$.

One obstacle to ascent is visible at a fixed horizontal frequency.
Choose three distinct axes $a,b,c$, with $c$ transverse. A real four-mode
polynomial at $\pm m e_c$ and $\pm(e_a-m e_c)$ is divergence free and vanishes
on any prescribed transverse-frequency slab when $m$ is sufficiently large.
For every sufficiently large Galerkin cutoff its initial derivative at $e_a$
in component $b$ equals $-2\pi i$, independently of $m$ and $\nu$.
Consequently a closed lower-dimensional equation on the retained coefficients
would assign the same initial state two different derivatives. Controlling
the omitted interactions by estimates remains possible.
[Arbitrarily high transverse modes](PriorityBase/AscentShear.lean)

## An exact high-frequency test

Fix any angular cutoff $K\ge0$. Let $Q_{\le K,N}$ be the squared homogeneous
$\dot H^{(D-1)/2}$ norm of the low-frequency part of the actual $N$th Galerkin
velocity. For every $D\ge2$ the native energy identity gives
\[
 \int_0^H Q_{\le K,N}^2\,dt\le
 \frac{K^{2(D-2)}\|a\|_2^4}{4\nu}.
\]
This bound is uniform in $H$ and $N$. It follows by Cauchy–Schwarz on the
modes and integration of the product of kinetic energy and dissipation.
Under the native per-datum analytical packages, regularity is equivalent to
finite $\liminf_{N\to\infty}\int_0^H Q_{>K,N}^2\,dt$ on every positive integer
horizon. The same $K$ works for all horizons. [Galerkin proof](PriorityBase/DimensionalAction.lean)

Consequently $B_k\iff B_D$ holds **exactly when** every occurrence of an
infinite high-frequency cutoff liminf for some $D$-datum and finite horizon
implies such an occurrence for some $k$-datum and finite horizon. The two
frequency thresholds can be chosen independently. The implication from
higher-dimensional failure to lower-dimensional failure remains to be proved
for arbitrary coupled data. [Obstruction transfer](PriorityBase/DimensionalAscent.lean)
