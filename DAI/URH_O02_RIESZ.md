# URH · The use of O02 and the split-prime estimate

20 December 2026 · [Six frozen roots](URH_LITERATURE_LINKS.md)

**Direct route, native check pending.** [source 54f5cf1875b8](https://github.com/randogelist/attack-on-stokes/tree/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz) · [request](https://github.com/randogelist/test/blob/a37e5de8f8c4a2796b2dc3eced35137c1806935e/requests/dai-urh-o02-riesz-54f5cf1875b8-e06.json) · [E-06](https://github.com/randogelist/test/actions/runs/50605772022/job/156150700842). All declaration references in this section describe the candidate.

The [frozen theorem](https://github.com/randogelist/attack-on-stokes/blob/7c38cee5261a5da3b12e0f3348a08ae407f56d6e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSplitPNT/main.lean#L20-L27) uses O02 to supply the literal Dedekind zero law. There are two separate questions.

| Question | Lean endpoint | Scope |
|---|---|---|
| Can literal Galois Dedekind GRH supply what URH uses from O02? | [URH_of_galois_grh_direct](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/main.lean#L18-L25) | O01 and O03–O06 pass through unchanged. |
| Does literal Galois Dedekind GRH give the frozen prime estimate? | [O02_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/7c38cee5261a5da3b12e0f3348a08ae407f56d6e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Chebotarev/main.lean#L22-L35) | The effective theorem remains an argument there. The Riesz approach below seeks a weaker estimate. |

## Direct descent to the literal Dedekind component

Write $Z(K)$ for [StripLaw](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L19-L21), the line law for every continuation
of $\zeta_K$ in the open strip. It has no existence clause. Write $Z_T$ for
[CofinalLaw](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L23-L24), the same law on an unbounded set of tower levels.
The [literal conjecture](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/The_end_of_rh/GaloisDedekindRH/Statement.lean#L12-L14)
does require existence. The distinction is retained in
[grh_iff_continuations_and_cofinal](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L56-L65).
For a fixed tower under O01 the equivalence reads

$$
\mathrm{GALOIS\_DEDEKIND\_RH}
\iff \mathrm{GaloisContinuations}\ \land\ Z_T .
$$

1. [cofinalLaw_of_grh](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L28-L31) applies the literal conjecture to each Galois stage, choosing $j=\max(J,3)$. Independently, [cofinalLaw_of_O02](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L33-L38) obtains $Z_T$ from O01 and the actual prime estimate by the original descent.
2. [stripLaw_of_cofinal](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L43-L53) treats a continuation $D$ of $\zeta_K$ and a zero $s$ in the open strip. The cyclotomic case already has its line law. Otherwise O01 gives a threshold for the relative factor and the tower gives a threshold for the embedding. Take one good level beyond both thresholds.
3. At this level a continuation $U$ is available and $U=Dq$ away from the pole by uniqueness of continuation. The existing [transfer_of_factor](https://github.com/randogelist/attack-on-stokes/blob/7c38cee5261a5da3b12e0f3348a08ae407f56d6e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSplitPNT/Spine/Tower.lean) transfers the zero even if $q$ vanishes there. The upper law gives $\Re s=1/2$.
4. [literal_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L78-L80) applies this argument to the project's literal labels. [universal_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/54f5cf1875b855fbac4d032dd51812d7b4fbf334/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L84-L89) works for an arbitrary family datum. The selected application retains the source of the selected family.

The project already gives a [direct automorphic route](https://github.com/randogelist/attack-on-stokes/blob/3d747660128f735ee81302da9600cdd357df59c7/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO01Artin/main.lean#L197-L211) through matched degree-one factors. The direct application above takes the field conjecture itself, with no auxiliary automorphic identification in the Dedekind slot. Both arguments leave the quantitative O02 statement open.

## Arithmetic approach to O02

**Candidate, native check pending.** [source b060600f4c0b](https://github.com/randogelist/attack-on-stokes/tree/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz) · [request](https://github.com/randogelist/test/blob/9b9ebb1cd3241f528e3ca7c29dc44c1ced4c029a/requests/dai-urh-o02-riesz-b060600f4c0b-e06.json) · [E-06](https://github.com/randogelist/test/actions/runs/50606229856/job/156152113293). The derivation below is on paper. Links identify the intended declarations.

Let $K/\mathbb Q$ be finite Galois of degree $d$. For a real row $v$ put

$$
 R_v(N)=\sum_{n<N}(1-n/N)v(n).
$$

Let $b_K(n)$ be $d$ on completely split primes and zero elsewhere.
Write $c_K$ for the Euler logarithm coefficients of $\zeta_K$, $v_K(n)=
\log n\,\Re c_K(n)$, and $w_K(n)=\log n\,b_K(n)$, with zero at $0,1$.
For any $a>1/2$, the new comparison is

$$
 0\le R_{v_K}(N)-R_{w_K}(N)\le C_{K,a}N^a,\qquad N\ge 1.
$$

1. A prime ideal of norm $p$ has inertia degree one. Away from the discriminant, the Galois property makes $p$ completely split whenever such an ideal exists. Hence $c_K(p)=b_K(p)$ except at finitely many primes. Both rows are supported on prime powers and bounded by $d$. This gives [field_split_prime_match](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Match.lean#L71-L91) with cutoff exponent two.
2. [prime_match_riesz](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tail.lean#L42-L69) uses the abscissa of absolute convergence of the difference. Logarithmic weighting preserves convergence strictly to the right of that abscissa. Thus $\sum_{n\ge2}|c_K(n)-b_K(n)|\log(n)n^{-a}$ is finite. Multiply this bound by $N^a$ and use $0\le 1-n/N\le1$ in the finite sum. Nonnegativity of the remaining place coefficients gives [riesz_discard](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L79-L86).
3. [field_riesz_exact](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L56-L64) gives the finite identity
   $R_{v_K}(N)=\mathrm{prefixAverage}(\mathrm{fieldError}(K),N)+(N-1)(N-2)/(2N)$
   for $N\ge1$. The pole row vanishes at one and equals one from two onwards. The correction differs from $N/2$ by $-3/2+1/N$.
4. [fourth_iff_fieldFourth](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L97-L99) exchanges the two lower bounds at $N=m^4$. [fourth_iff_mean](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L94-L96) recovers the split-prime estimate from the all-integer lower bound on the averaged field error. The converse uses the earlier fourth-power interpolation. There is no exponent loss.

Consequently [O02_iff_field_riesz](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L28-L32) and
[O02_iff_mean_levels](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L34-L38) preserve the same tower, the same
cofinal witnesses $j\ge3$, and the same exponents $a_j=1/2+1/j$.
The constants can vary with $j$. Neither equivalence assumes GRH,
a field completion, an effective prime count, or any of O01 and O03–O06.

## What is needed from the zero statement

The [literal conjecture](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/The_end_of_rh/GaloisDedekindRH/Statement.lean#L12-L14)
quantifies over actual Galois fields. Its
[field predicate](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/The_end_of_rh/DedekindRH/Statement.lean#L18-L29)
requires existence of a continuation and the open-strip zero law.
[DedekindRieszLower](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L41-L43) asks for the implication
from this predicate to the lower bound for $R_{v_K}(m^4)$ at every
$a>1/2$. [lower_iff_prefix](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L45-L54) expresses the same task
using the project's existing one-sided averaged field error. Its
[application to O02](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L61-L68) uses $j=\max(J,3)$ at a requested
threshold $J$. Taking effective Chebotarev as an input also supplies this
implication by [lower_of_effective](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L56-L59).

For a second route, [FormulaData](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L77-L78) asks for a pole-cleared
field completion with the required order bound and the paired identity
described below. [O02_of_cofinal_formulas](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L94-L101)
only needs such data on a cofinal set of levels. The
[selected application](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L168-L176) also retains
the original O01 and O03–O06 premises.

## Analytical transfer through adjacent samples

The [Euler inequality](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Trig.lean#L72-L93) for $\sigma>1$ is

$$
 1\le |\zeta_K(\sigma)^3\zeta_K(\sigma+it)^4\zeta_K(\sigma+2it)|.
$$

It follows from $3+4\Re z+\Re z^2=2(1+\Re z)^2$ for $|z|=1$ and
nonnegative, real Euler-log coefficients. A zero at $1+it$, $t\ne0$,
would make this product tend to zero from the right, since the four
vanishing factors dominate the third power of the pole. This yields
[continuation_boundary](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Horizontal.lean#L108-L116). At one, the real-axis
residue determines the cleared function by continuity. Hence
[boundary_free](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Boundary.lean#L49-L58) for a supplied completion. Reflection and
literal GRH now place every completed root on the critical line by
[field_root_line](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Line.lean#L22-L46).

For $x\ge 1$ set

$$
 W_z(x)=\int_1^x (1-t/x)t^{z-1}\,dt,\qquad
 P_z(x)=W_z(x)-W_{z-2}(x).
$$

For each completed root $\rho=1/2+i\gamma$ the
[paired kernel](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Kernel.lean#L17-L19) is

$$
 P_\rho(x)=\frac{x^\rho}{\rho(\rho+1)}
 -\frac{x^{\rho-2}}{(\rho-2)(\rho-1)}
 +\frac{2}{\rho(\rho-2)}-\frac{2/x}{(\rho+1)(\rho-1)} .
$$

Pairing the two constant terms gives the quadratic decay needed for
absolute summation. The [kernel estimate](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Kernel.lean#L46-L85) gives
$|P_\rho(x)|\le 24\sqrt{x}/(1+\gamma^2)$ including $\gamma=0$.
With analytic multiplicities $m_\rho$, the
[single sample at three](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mass.lean#L28-L38) controls
$\sum_\rho m_\rho/(1+\gamma^2)$ using the completed order bound.
The [archimedean terms](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Arch.lean#L19-L48) are each at most $\log x$.

The outstanding [paired identity](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L57-L62) for $x=m^4$ is

$$
 R_{(1-n^{-2})v_K}(x)= W_1(x)-W_{-1}(x)
 -\sum_\mu \Re W_{-\mu}(x)-\sum_\rho m_\rho \Re P_\rho(x).
$$

Here $\mu$ ranges over the gamma shifts of the same completion.
Since $W_1(x)=x/2-1+1/(2x)$, [square_root_field](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L75-L96)
yields $R_{v_K}(x)\ge x/2-C_K\sqrt{x}$ under the displayed
assumptions. The factor $1-n^{-2}$ can be discarded in this direction
by [paired_le_field](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L69-L73). The split-prime transfer uses
$a>1/2$.

## Reconstructing the paired identity

On paper the compact moment calculation recovers the formula without
a contour shift. The shift in $\Gamma_{\mathbb R}$ satisfies
$\Gamma_{\mathbb R}(z+2)=z\Gamma_{\mathbb R}(z)/(2\pi)$.
Subtract the logarithmic derivatives at $s$ and $s+2$.
The exponential factor cancels. Put $s=5+2j$ and $a_n=(1-n^{-2})v_K(n)$
for $n\ge1$, with $a_0=0$. From the
[prime difference](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L46-L55) and
[zero difference](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L65-L70) we obtain

$$
 \sum_{n\ge1}\frac{a_n}{n^s}
 =\frac1{s-1}-\frac1{s+1}-\sum_\mu\Re\frac1{s+\mu}
 -\sum_\rho m_\rho\Re\left(\frac1{s-\rho}-\frac1{s+2-\rho}\right).
$$

For a function $H$ on $[1,\infty)$ put
$h(y)=y^{3/2} H(1/\sqrt y)/2$ on $0<y\le1$ and $h(0)=0$.
Its $j$th moment on $[0,1]$ is $\int_1^\infty H(x)x^{-s-1}dx$.
Using the tail $5,7,\ldots$ ensures continuity at zero for $H=O(x\log x)$.

**Prime side.** For $H=R_a$ at real $x$, the $n$th term of $h$ is
$a_n y^{3/2}(1-n\sqrt y)_+/2$. Its support lies in $y\le n^{-2}$.
The majorant $a_n/n^3$ is summable by the arithmetic sample at three.
This gives continuity and permits integration term by term. With $t=\sqrt y$,

$$
 \int_0^{1/n} a_n t^{4+2j}(1-nt)\,dt
 =\frac{a_n}{n^s s(s+1)} .
$$

**Spectral side.** If $\Re z<s$, integration in the order $1\le t\le x$
gives

$$
 \int_1^\infty W_z(x)x^{-s-1}dx
 =\int_1^\infty t^{z-1}
       \left(\int_t^\infty (1-t/x)x^{-s-1}dx\right)dt
 =\frac1{s(s+1)(s-z)} .
$$

Replacing $z$ with $\Re z$ majorizes the absolute integral. This treats
$z=1,-1,-\mu$ even for $\mu=0,1$ without dividing by the shift.
For the zero terms, apply the formula to each **pair** $\rho,\rho-2$
before taking the series. Integration of $W_z$ gives
$x^z/(z(z+1))-1/z+1/(x(z+1))$ when $z\ne0,-1$.
Both exponents of every pair avoid those exceptions on the critical line.
The resulting compact summands are bounded by
$12m_\rho y^{5/4}/(1+\gamma^2)$, uniformly summable on $[0,1]$.
Each summand extends continuously by zero there. This justifies the
series interchange and continuity at zero for the zero contribution.
The two elementary terms and finitely many archimedean terms also
extend by zero since $|W_{-\mu}(x)|\le\log x$ and $W_1(x)=O(x)$.

**Uniqueness.** Division of the sampled identity by $s(s+1)$ now
identifies every monomial moment of the two compact rows. For their
continuous real difference $h$ the bounded functional
$f\mapsto\int_0^1 h(y) f(y)\,dy$ vanishes on the monomials. Apply the
project's Hausdorff uniqueness theorem and test with $f=h$ to get
$\int_0^1 h(y)^2\,dy=0$. Continuity gives $h=0$ everywhere. Evaluate at
$y=x^{-2}$ and cancel the positive prefactor. The result holds for every
real $x\ge1$, in particular at $m^4$.

## What remains in Lean

This revision includes [the gamma recurrence](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L106-L114), [continuity of the prime row](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L163-L167), [the prime moments](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L170-L196) and [continuous moment uniqueness](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Moments.lean#L59-L88). The remaining [MomentData](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recover.lean#L47-L53) fields ask for spectral continuity and its moment formula. [O02_of_cofinal_samples](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L114-L120) uses them on cofinal levels of the original tower. [order_of_hecke](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L128-L136) passes a growth bound through the normalization by 2π. [O02_of_cofinal_hecke](https://github.com/randogelist/attack-on-stokes/blob/b060600f4c0bdec2b266b77082ecfcf13e1d4062/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L140-L148) reuses the O01 Hecke completion and permits the spectral calculation to use the line law.

The cofinal field completion and its order bound are still required.
One can normalize the classical completed Dedekind zeta function with
$s(s-1)$ by moving a single shift from zero to two, absorbing $s$
up to a nonzero constant. The functional equation and growth estimate must
hold for that same object. The definition of Galois Dedekind GRH supplies
continuations and their open-strip law without those additional fields.

No unconditional proof of GRH, no prime estimate from the literal zero
law alone, and no new closure of a frozen arithmetic root is claimed.
