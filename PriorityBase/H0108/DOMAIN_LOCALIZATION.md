# Comparing periodic and Euclidean flows on expanding balls

Fix $d\ge3$ and $\nu>0$. For every admissible datum $a$ on the unit torus the
construction below specifies a family of Euclidean Schwartz data $a_R$.
For classical mild solutions there is the following characterization of
periodic solvability:

> $B_d$ holds if and only if, for every $a$ and every finite $H>0$, there
> exist arbitrarily large $R$ for which the Euclidean solution from $a_R$
> exists through $H$ and satisfies $\sup_{[0,H]\times B_R}|U_R|\le M(a,H)$.

The radius-independent bound is essential. The assertion $A_d$ gives global
solvability for each individual $a_R$. To deduce $B_d$ from $A_d$ by this
route one must obtain the bound along a single sequence of radii on each
window. The characterization uses classical local well-posedness, the
finite-energy identity, and the Oseen kernel estimate. Its analytical proof
and the portions verified in Lean are detailed below.

## Building the comparison data

The periodic Fourier coefficients give a smooth bounded skew potential
$A_{ij}$ with $\sum_j\partial_j A_{ij}=a_i$ on the periodic lift. Use a fixed
smooth bump $\chi$ equal to one on $B_3$ and zero outside $B_4$. Define
\[
 a_{R,i}=\sum_j\partial_j\big(\chi(x/R)A_{ij}(x)\big).
\]
Skew symmetry gives exact solenoidality. The field equals the lift of $a$
on $\overline B_{2R}$, vanishes outside $\overline B_{4R}$, and satisfies
$\|a_R-\chi(\cdot/R)a\|_\infty\le C_a/R$. Hence $\|a_R\|_\infty$ stays bounded
and $\|a_R\|_2^2\le C_a'R^d$ for $R\ge1$. All spatial derivatives agree on
the strict inner ball. These statements use the native Euclidean datum class.
[Cutoff product rule](PriorityBase/SolenoidalCutoff.lean) · [Fourier potential and localized datum](PriorityBase/LocalizationPotential.lean) · [Energy and derivative bounds](PriorityBase/DomainLocalization.lean)

For the change in stress $F=a_R\otimes a_R-a\otimes a$, which vanishes on
$\overline B_{2R}$, the exterior Newtonian integral for the pressure-gradient
difference on $B_R$ is bounded componentwise by $C(d,a)/R$. Indeed the third
derivative of the fundamental solution of $-\Delta$ has size at most
$C_d|z|^{-d-1}$, whose integral off $B_R$ is $C'_d/R$. Lean verifies the
third derivative with the surface-area normalization, the integral, and the
bound for the specified data. Identifying this exterior integral with the
difference of canonical pressure gradients uses the distributional identity
$\partial_k p=\sum_{ij}\partial_k\partial_i\partial_j(-\Delta)^{-1}
(a_i a_j)$, with the periodic multiplier killing the constant mode. Local
contact terms vanish since the stresses agree near each observation point.
[Newtonian derivative](PriorityBase/NewtonianPressure.lean) · [Exterior estimates](PriorityBase/PressureLocalization.lean)

In the opposite direction, a compactly supported Euclidean datum inside a
box of side $L$ yields the admissible unit-torus periodization of $L a(Lx)$.
With cyclic Fourier frequencies, its velocity coefficients are
$L^{1-d}\widehat a(k/L)$ and its quadratic stress coefficients are
$L^{2-d}\widehat{a_i a_j}(k/L)$. The full pressure-projected stress plus
viscous drift symbol at $k$ equals $L^{3-d}$ times the Euclidean symbol at
$k/L$. Lean also checks the initial state and derivative of the native finite
Galerkin ODE, using its own truncated discrete right-hand side. The
positive-time comparison of the two nonlinear truncations remains open. The
full classical evolutions on growing boxes admit a different comparison on
each strictly preterminal window. [Expanding boxes](EXPANDING_BOXES.md)
[Periodization and drift proofs](PriorityBase/PeriodizedData.lean)

## From a radius-independent interior bound to periodic regularity

Choose successful radii tending to infinity on $[0,H]$. For each smooth
finite-energy Euclidean solution, the energy identity gives
$\sup_t\|U_R(t)\|_2^2\le C_a R^d$. In the mild equation, let $G_{\nu t}$
be the heat kernel and $K_{\nu t}$ the kernel of
$e^{\nu t\Delta}\mathbb P\operatorname{div}$. Write $V_R$ for the mild
right-hand side after restricting the stress $U_R\otimes U_R$ to $B_R$.
The estimates
\[
 |K_{\nu t}(z)|\le C_d(\sqrt{\nu t}+|z|)^{-d-1},\qquad
 \|K_{\nu t}\|_1\le C_d(\nu t)^{-1/2}
\]
give a global uniform bound on $V_R$, since the retained stress is bounded
by $M^2$. For $|x|\le R/2$ the omitted stress contributes at most
$C_d H R^{-d-1}\sup_t\|U_R(t)\|_2^2=O_{a,H}(R^{-1})$. This step needs only
energy outside $B_R$. The spatial majorization is verified by
`exterior_stress_of_energy`. [Maekawa and Terasawa, Lemma 3.1](https://eprints.lib.hokudai.ac.jp/dspace/bitstream/2115/69549/1/pre741.pdf)

The heat terms converge locally uniformly, including at the initial time,
by exact agreement on growing balls and the uniform datum bound. The
Duhamel terms are equicontinuous in space and time by translation continuity
of the Oseen kernel in $L^1((0,H)\times\mathbb R^d)$, extended by zero in
time. Compactness on each spacetime compact set and a diagonal subsequence
give a locally uniform limit of $V_R$ and $U_R$. Dominated convergence for
the bounded retained stresses gives the mild equation on $\mathbb R^d$ for
the limit. Each lattice translation solves the same equation from the same
periodic lift. Bounded mild uniqueness therefore makes the limit periodic.
It is smooth from the smooth periodic initial datum and continues beyond
$H$ by bounded-velocity local theory. Applying this on every horizon gives
$B_d$.

The native theorem `regular_of_localized_flows` takes preterminal pointwise
convergence and an interior bound on the same sequence of true localized
Euclidean flows. It proves periodic continuation by the terminal Serrin
criterion. The Oseen compactness argument giving that convergence is
analytical. [Lean continuation theorem](PriorityBase/DomainLocalization.lean)

## Why periodic solvability supplies the comparison family

Assume $B_d$. For $0\le\lambda\le1$ let $v_\lambda$ be the periodic solution
with initial datum $\lambda a$, periodically extended in space. On the fixed
window $[0,H]$ these fields are uniformly bounded and Lipschitz in $\lambda$
in the supremum norm. Smooth dependence on each finite smooth window in
$H^s$, $s>d/2+1$, gives a local bound and local Lipschitz dependence around
each parameter. Compactness of $[0,1]$ makes the bounds uniform.

Set $b_R(t,x)=v_{\chi(x/R)}(t,x)$. At observation point $x$, use the genuine
mild identity for the fixed parameter $\lambda=\chi(x/R)$. In the heat
term, replacing $\lambda a$ by $a_R$ costs $O_{a,H}(R^{-1})$ by the cutoff
product rule and the Gaussian first moment. In the stress term at source
point $y$, replacing $\chi(x/R)$ by $\chi(y/R)$ costs at most
$C_{a,H}\min(|x-y|/R,1)$. For $\ell=\sqrt{\nu h}\le R$,
\[
 \int_{\mathbb R^d}|K_{\nu h}(z)|\min(|z|/R,1)\,dz
 \le C_d R^{-1}(1+\log(R/\ell)).
\]
Split the radial integral at $\ell$ and $R$. Integrating in $h\in(0,H]$
leaves a uniform defect $\epsilon_R=O_{a,H,\nu}((1+\log R)/R)$ for $b_R$
in the full projected mild equation started from the exact solenoidal $a_R$.

Let $U_R$ be the genuine Euclidean local solution. As long as
$D(t)=\|U_R(t)-b_R(t)\|_\infty\le1$, subtraction of the mild equations gives
\[
 D(t)\le\epsilon_R+C\int_0^t(t-s)^{-1/2}D(s)\,ds,
\]
with $C$ independent of $R$. Iterating the time convolution yields a finite
window-dependent factor multiplying $\epsilon_R$ (the $m$-th time integral
is $\Gamma(1/2)^m t^{m/2}/\Gamma(1+m/2)$). For all sufficiently large $R$
the difference stays below $1/2$ up to $H$. This also extends the solution if
a shorter lifespan is proposed. The resulting uniform bound even holds on all
of $\mathbb R^d$. This argument uses the full mild defect of $b_R$ and does
not require $b_R$ itself to be solenoidal.
