# URH · The use of O02 and the split-prime estimate

20 December 2026 · [Active endpoints](URH_ACTIVE_ENDPOINTS.md) · [Original six roots](URH_LITERATURE_LINKS.md)

**O02 has left the active URH checklist.** The direct proof supplies the Dedekind component from O01 and Galois Dedekind GRH. The arithmetic work below concerns the original split-prime estimate.

**Native work check passed on E-06.** [Source 37539c5331df](https://github.com/randogelist/attack-on-stokes/tree/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz) · [Build and axiom readout](https://github.com/randogelist/test/actions/runs/50607483648/job/156156080553)

**102 declarations in one build.** 98 use only standard Lean axioms. The four selected URH corollaries also use RHAX00_FAMILY_DATA. The [complete axiom index](#native-evidence) records each declaration. The native log includes unused-tactic and simplification warnings in the zero-kernel proof.

The [frozen theorem](https://github.com/randogelist/attack-on-stokes/blob/7c38cee5261a5da3b12e0f3348a08ae407f56d6e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSplitPNT/main.lean#L20-L27) uses O02 to supply the literal Dedekind zero law. There are two separate questions.

| Question | Lean endpoint | Scope |
|---|---|---|
| Can literal Galois Dedekind GRH supply what URH uses from O02? | [URH_of_galois_grh_direct](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/main.lean#L19-L26) | O01 and O03–O06 pass through unchanged. |
| Does literal Galois Dedekind GRH give the frozen prime estimate? | [O02_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/7c38cee5261a5da3b12e0f3348a08ae407f56d6e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Chebotarev/main.lean#L22-L35) | Still open. [O02_of_cofinal_kernels](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L152-L160) reduces the arithmetic direction to the Hecke completion, growth control and three kernel obligations. |

## Direct descent to the literal Dedekind component

Write $Z(K)$ for [StripLaw](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L19-L21), the line law for every continuation
of $\zeta_K$ in the open strip. It has no existence clause. Write $Z_T$ for
[CofinalLaw](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L23-L24), the same law on an unbounded set of tower levels.
The [literal conjecture](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/The_end_of_rh/GaloisDedekindRH/Statement.lean#L12-L14)
does require existence. The distinction is retained in
[grh_iff_continuations_and_cofinal](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L56-L65).
For a fixed tower under O01 the equivalence reads

$$
\mathrm{GALOIS\_DEDEKIND\_RH}
\iff \mathrm{GaloisContinuations}\ \land\ Z_T .
$$

1. [cofinalLaw_of_grh](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L28-L31) applies the literal conjecture to each Galois stage, choosing $j=\max(J,3)$. Independently, [cofinalLaw_of_O02](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L33-L38) obtains $Z_T$ from O01 and the actual prime estimate by the original descent.
2. [stripLaw_of_cofinal](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L43-L53) treats a continuation $D$ of $\zeta_K$ and a zero $s$ in the open strip. The cyclotomic case already has its line law. Otherwise O01 gives a threshold for the relative factor and the tower gives a threshold for the embedding. Take one good level beyond both thresholds.
3. At this level a continuation $U$ is available and $U=Dq$ away from the pole by uniqueness of continuation. The existing [transfer_of_factor](https://github.com/randogelist/attack-on-stokes/blob/7c38cee5261a5da3b12e0f3348a08ae407f56d6e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSplitPNT/Spine/Tower.lean) transfers the zero even if $q$ vanishes there. The upper law gives $\Re s=1/2$.
4. [literal_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L78-L80) applies this argument to the project's literal labels. [universal_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L84-L89) works for an arbitrary family datum. The selected application retains the source of the selected family.

The project already gives a [direct automorphic route](https://github.com/randogelist/attack-on-stokes/blob/3d747660128f735ee81302da9600cdd357df59c7/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO01Artin/main.lean#L197-L211) through matched degree-one factors. The direct application above takes the field conjecture itself, with no auxiliary automorphic identification in the Dedekind slot. Both arguments leave the quantitative O02 statement open.

The [original arithmetic check](https://github.com/randogelist/test/actions/runs/50604184385/job/156145741979) covered 62 declarations. The [direct descent check](https://github.com/randogelist/test/actions/runs/50605772022/job/156150700842) added eight distinct declarations. Their [separate readouts](https://github.com/randogelist/attack-on-stokes/blob/c3ced23998faacd9dd91992e3c8ee2363d3dfbb5/DAI/URH_O02_RIESZ.md) are preserved. The combined count below already includes those 70 declarations.

## Arithmetic approach to O02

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

1. A prime ideal of norm $p$ has inertia degree one. Away from the discriminant, the Galois property makes $p$ completely split whenever such an ideal exists. Hence $c_K(p)=b_K(p)$ except at finitely many primes. Both rows are supported on prime powers and bounded by $d$. This gives [field_split_prime_match](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Match.lean#L71-L91) with cutoff exponent two.
2. [prime_match_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tail.lean#L42-L69) uses the abscissa of absolute convergence of the difference. Logarithmic weighting preserves convergence strictly to the right of that abscissa. Thus $\sum_{n\ge2}|c_K(n)-b_K(n)|\log(n)n^{-a}$ is finite. Multiply this bound by $N^a$ and use $0\le 1-n/N\le1$ in the finite sum. Nonnegativity of the remaining place coefficients gives [riesz_discard](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L79-L86).
3. [field_riesz_exact](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L56-L64) gives the finite identity
   $R_{v_K}(N)=\mathrm{prefixAverage}(\mathrm{fieldError}(K),N)+(N-1)(N-2)/(2N)$
   for $N\ge1$. The pole row vanishes at one and equals one from two onwards. The correction differs from $N/2$ by $-3/2+1/N$.
4. [fourth_iff_fieldFourth](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L97-L99) exchanges the two lower bounds at $N=m^4$. [fourth_iff_mean](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L94-L96) recovers the split-prime estimate from the all-integer lower bound on the averaged field error. The converse uses the earlier fourth-power interpolation. There is no exponent loss.

Consequently [O02_iff_field_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L28-L32) and
[O02_iff_mean_levels](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L34-L38) preserve the same tower, the same
cofinal witnesses $j\ge3$, and the same exponents $a_j=1/2+1/j$.
The constants can vary with $j$. Neither equivalence assumes GRH,
a field completion, an effective prime count, or any of O01 and O03–O06.

Here is the exact quantifier order. For every $J$ choose $j\ge\max(J,3)$,
then set $K=T_j$ and $a=1/2+1/j$. Any one of the following three
inequalities suffices on an eventual tail. The constants and thresholds
are allowed to depend on $j$ and can change between rows.

| Statement on the chosen level | Lower bound | Cutoffs |
|---|---|---|
| Frozen O02 | $R_{w_K}(m^4)\ge m^4/2-C_j m^{2+4/j}$ | all sufficiently large $m$ |
| Full coefficients | $R_{v_K}(m^4)\ge m^4/2-C_j m^{2+4/j}$ | all sufficiently large $m$ |
| [MeanLower](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSplitPNT/Spine/Mellin.lean#L27-L28) | $\mathrm{prefixAverage}(\mathrm{fieldError}(K),N)\ge -C_jN^a$ | all sufficiently large integers $N$ |

The direct proof of the first two comparisons uses no assumption about
an upper field in an extension. In particular no common choice of $C_j$
or threshold across the tower is required.

## What is needed from the zero statement

The [literal conjecture](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/The_end_of_rh/GaloisDedekindRH/Statement.lean#L12-L14)
quantifies over actual Galois fields. Its
[field predicate](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/The_end_of_rh/DedekindRH/Statement.lean#L18-L29)
requires existence of a continuation and the open-strip zero law.
[DedekindRieszLower](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L41-L43) asks for the implication
from this predicate to the lower bound for $R_{v_K}(m^4)$ at every
$a>1/2$. [lower_iff_prefix](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L45-L54) expresses the same task
using the project's existing one-sided averaged field error. Its
[application to O02](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L61-L68) uses $j=\max(J,3)$ at a requested
threshold $J$. Taking effective Chebotarev as an input also supplies this
implication by [lower_of_effective](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L56-L59).

For a second route, [FormulaData](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L77-L78) asks for a pole-cleared
field completion with the required order bound and the paired identity
described below. [O02_of_cofinal_formulas](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L94-L101)
only needs such data on a cofinal set of levels. The
[selected application](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L180-L188) also retains
the original O01 and O03–O06 premises.

## Analytical transfer through adjacent samples

The [Euler inequality](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Trig.lean#L72-L93) for $\sigma>1$ is

$$
 1\le |\zeta_K(\sigma)^3\zeta_K(\sigma+it)^4\zeta_K(\sigma+2it)|.
$$

It follows from $3+4\Re z+\Re z^2=2(1+\Re z)^2$ for $|z|=1$ and
nonnegative, real Euler-log coefficients. A zero at $1+it$, $t\ne0$,
would make this product tend to zero from the right, since the four
vanishing factors dominate the third power of the pole. This yields
[continuation_boundary](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Horizontal.lean#L108-L116). At one, the real-axis
residue determines the cleared function by continuity. Hence
[boundary_free](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Boundary.lean#L49-L58) for a supplied completion. Reflection and
literal GRH now place every completed root on the critical line by
[field_root_line](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Line.lean#L22-L46).

For $x\ge 1$ set

$$
 W_z(x)=\int_1^x (1-t/x)t^{z-1}\,dt,\qquad
 P_z(x)=W_z(x)-W_{z-2}(x).
$$

For each completed root $\rho=1/2+i\gamma$ the
[paired kernel](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Kernel.lean#L17-L19) is

$$
 P_\rho(x)=\frac{x^\rho}{\rho(\rho+1)}
 -\frac{x^{\rho-2}}{(\rho-2)(\rho-1)}
 +\frac{2}{\rho(\rho-2)}-\frac{2/x}{(\rho+1)(\rho-1)} .
$$

Pairing the two constant terms gives the quadratic decay needed for
absolute summation. The [kernel estimate](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Kernel.lean#L46-L85) gives
$|P_\rho(x)|\le 24\sqrt{x}/(1+\gamma^2)$ including $\gamma=0$.
With analytic multiplicities $m_\rho$, the
[single sample at three](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mass.lean#L28-L38) controls
$\sum_\rho m_\rho/(1+\gamma^2)$ using the completed order bound.
The [archimedean terms](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Arch.lean#L19-L48) are each at most $\log x$.

The outstanding [paired identity](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L57-L62) for $x=m^4$ is

$$
 R_{(1-n^{-2})v_K}(x)= W_1(x)-W_{-1}(x)
 -\sum_\mu \Re W_{-\mu}(x)-\sum_\rho m_\rho \Re P_\rho(x).
$$

Here $\mu$ ranges over the gamma shifts of the same completion.
Since $W_1(x)=x/2-1+1/(2x)$, [square_root_field](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L75-L96)
yields $R_{v_K}(x)\ge x/2-C_K\sqrt{x}$ under the displayed
assumptions. The factor $1-n^{-2}$ can be discarded in this direction
by [paired_le_field](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L69-L73). The split-prime transfer uses
$a>1/2$.

## Reconstructing the paired identity on paper

On paper the compact moment calculation recovers the formula without
a contour shift. The shift in $\Gamma_{\mathbb R}$ satisfies
$\Gamma_{\mathbb R}(z+2)=z\Gamma_{\mathbb R}(z)/(2\pi)$.
Subtract the logarithmic derivatives at $s$ and $s+2$.
The exponential factor cancels. Put $s=5+2j$ and $a_n=(1-n^{-2})v_K(n)$
for $n\ge1$, with $a_0=0$. From the
[prime difference](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L46-L55) and
[zero difference](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L65-L70) we obtain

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

### Elementary compact integrals

The two exceptional shifts admit explicit formulas. With $u=\sqrt y$
and $0<u\le1$,

$$
 W_0(1/u)=-\log u-1+u,\qquad
 W_{-1}(1/u)=1-u+u\log u.
$$

For $z\ne0,-1$ the compact moment, in the $u$ variable, becomes

$$
 \frac1{z(z+1)(s-z)}
 -\frac1{zs}+\frac1{(z+1)(s+1)}
 =\frac1{s(s+1)(s-z)} .
$$

Indeed $y^{3/2}y^j\,dy/2=u^{s-1}du$. Integrate the three terms of
$W_z(1/u)$ against this power. At $z=0$ the expression is
$1/s^2-1/s+1/(s+1)=1/(s^2(s+1))$. At $z=-1$ it is
$1/s-1/(s+1)-1/(s+1)^2=1/(s(s+1)^2)$.
The identity $\int_0^1 u^{s-1}\log u\,du=-1/s^2$ follows by parts.
Every other scalar integral uses only
$\int_0^1 u^{w-1}\,du=1/w$ for $\Re w>0$.
In particular $\Re(s-\rho)$ and $\Re(s+2-\rho)$ are positive.
For a root of ordinate $\gamma$, taking the real part of $1/(s-\rho)$
gives $(s-1/2)/((s-1/2)^2+\gamma^2)$, exactly the centered pole
coefficient before multiplication by the analytic multiplicity.
These identities offer a calculation of the individual moments using
only integrals on the unit interval.

**Numerical check of normalization.** Independent quadrature on 56
prime terms, 48 scalar kernels and 40 paired kernels at eight odd
samples agreed with the formulas above to maximum absolute error below
$1.2\cdot10^{-15}$. The tests include the logarithmic limits $z=0,-1$
and a zero of ordinate zero. They check signs and powers in the formulas
and supply no formal evidence.

## What remains in Lean

[O02_of_cofinal_kernels](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L152-L160) reduces the spectral calculation
to the finite part and individual zero terms. One and the same Hecke completion
must work on each chosen level.

| Part | Transfer | Input retained |
|---|---|---|
| Field | [order_of_hecke](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L128-L136) | The [Hecke datum](https://github.com/randogelist/attack-on-stokes/blob/95a1d5606f7c834b8287576cf4d44219ecf31bbd/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO01Artin/Spine/Hecke.lean) and [HeckeGrowth](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L124-L126) below order two |
| Sampled slopes | [paired_sample](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L108-L116) | The completion and growth above |
| Compact prime side | [prime_compact_cont](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L167-L171), [prime_compact_moment](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L174-L200) | The prime series of the supplied completion |
| Spectral sum | [root_countable](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L19-L28), [compactZero_single](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L86-L100), [compactZero_interchange](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L108-L133) | The same completion, growth and the field line law |
| Moment matching | [moments_of_kernels](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L157-L173), [formula_of_moments](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recover.lean#L64-L71) | [KernelMoments](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L147-L155) for that completion |
| Recovery | [continuous_zero_of_moments](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Moments.lean#L59-L90), [compact_recovery](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recover.lean#L26-L48) | Continuity and equality of all compact moments |

For each $y\in[0,1]$ the cruder bound
$12y\,m_\rho/(1+\gamma^2)$ in [compactZero_linear](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L35-L54)
already gives continuity at zero and a summable envelope.
[compactZero_interchange](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L108-L133) uses countability from
finite intersections of the root set with compact disks.
This is the step needed to sum the individual identities.

The three fields of [KernelMoments](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L147-L155) are explicit.
The finite part is $W_1-W_{-1}-\sum_\mu\Re W_{-\mu}$.
Its compact row must be continuous and have the displayed moments.
Each individual paired zero kernel must have its displayed moment.
There is no assumption about the integral of an infinite zero sum.
The derivation above supplies the integral calculations on paper.

A common next lemma for all three fields is the following. For $\Re z\le1$
and $0<y\le1$ let $B_z(y)=y^{3/2}W_z(1/\sqrt y)/2$ and set $B_z(0)=0$.
Then $B_z$ is continuous on $[0,1]$ and, for $s=5+2j$,

$$
 \int_0^1 B_z(y)y^j\,dy=\frac1{s(s+1)(s-z)}.
$$

At zero use $|W_z(x)|\le W_1(x)\le x/2$, so $|B_z(y)|\le y/4$.
Away from zero the elementary formulas give continuity. Take the real
parts and the finite signed sum at $1,-1,-\mu$ for the finite fields.
For a root $\rho$, subtract the instances at $\rho$ and $\rho-2$
and multiply by the multiplicity to give the individual zero field.
The identification of the elementary formulas with the integral defining
$W_z$ is included in this task. No zero sum enters the common lemma.

Two earlier interfaces remain available. [O02_of_cofinal_samples](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L114-L120)
accepts the aggregated [MomentData](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recover.lean#L51-L57), and
[O02_of_cofinal_hecke](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L140-L148) takes those data for the
O01 Hecke normalization. The kernel formulation allows the field line law
to be used in the calculation.

The cofinal field completion and its order bound are still required.
One can normalize the classical completed Dedekind zeta function with
$s(s-1)$ by moving a single shift from zero to two, absorbing $s$
up to a nonzero constant. The functional equation and growth estimate must
hold for that same object. The definition of Galois Dedekind GRH supplies
continuations and their open-strip law without those additional fields.

No unconditional proof of GRH, no prime estimate from the literal zero
law alone, and no new closure of a frozen arithmetic root is claimed.

## Native evidence

The [immutable request](https://github.com/randogelist/test/blob/2f5daa815f47163b1ed2d3daa3d4b6c185317495/requests/dai-urh-o02-riesz-37539c5331df-e06.json) matches the source, target, slot and terminal build receipt. E-06 returned exit 0. Exactly 102 public declarations match the requested print lines. 98 use only standard Lean axioms. The 4 selected applications [URH_of_field_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L162-L169), [URH_of_grh_and_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L171-L178), [URH_of_cofinal_formulas](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L180-L188), [URH_of_galois_grh_direct](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/main.lean#L19-L26) also use RHAX00_FAMILY_DATA. No sorryAx appears. Hypotheses are part of theorem types and remain visible above. This records a native work check. Final certification, database admission and binary publication are separate.

<details>
<summary>Public declaration index</summary>

| Declaration | Axioms |
|---|---|
| [cofinalLaw_of_grh](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L28-L31) | Standard |
| [cofinalLaw_of_O02](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L33-L38) | Standard |
| [stripLaw_of_cofinal](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L43-L53) | Standard |
| [grh_iff_continuations_and_cofinal](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L56-L65) | Standard |
| [literal_of_cofinal](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L67-L76) | Standard |
| [literal_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L78-L80) | Standard |
| [universal_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L84-L89) | Standard |
| [splitRow_norm_le](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Match.lean#L25-L31) | Standard |
| [degree_one_of_atNorm](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Match.lean#L36-L52) | Standard |
| [field_split_at_prime](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Match.lean#L54-L68) | Standard |
| [field_split_prime_match](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Match.lean#L71-L91) | Standard |
| [prime_match_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tail.lean#L42-L69) | Standard |
| [splitRow_log](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L26-L35) | Standard |
| [fieldLambda_nonneg](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L37-L44) | Standard |
| [riesz_mono](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L46-L53) | Standard |
| [split_le_field](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L55-L57) | Standard |
| [fieldFourth_of_fourth](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L59-L63) | Standard |
| [paired_le_field](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L69-L73) | Standard |
| [riesz_discard](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L79-L86) | Standard |
| [fourth_of_fieldFourth](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L88-L95) | Standard |
| [fourth_iff_fieldFourth](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Compare.lean#L97-L99) | Standard |
| [fieldError_one](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L18-L26) | Standard |
| [field_prefix](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L28-L39) | Standard |
| [field_prefix_total](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L41-L54) | Standard |
| [field_riesz_exact](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L56-L64) | Standard |
| [fieldFourth_of_mean](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L66-L86) | Standard |
| [fourth_of_mean](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L90-L92) | Standard |
| [fourth_iff_mean](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L94-L96) | Standard |
| [fieldFourth_iff_mean](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L98-L100) | Standard |
| [lower_iff_fourth](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mean.lean#L102-L110) | Standard |
| [reciprocal_kernel_le](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mass.lean#L16-L22) | Standard |
| [mass_le_first_pole](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mass.lean#L28-L38) | Standard |
| [reciprocal_mass_summable](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mass.lean#L41-L44) | Standard |
| [reciprocal_mass_of_expansion](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mass.lean#L46-L48) | Standard |
| [field_reciprocal_mass](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Mass.lean#L50-L54) | Standard |
| [field_root_line](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Line.lean#L22-L46) | Standard |
| [archTerm_le_log](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Arch.lean#L19-L48) | Standard |
| [archTerm_le](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Arch.lean#L50-L56) | Standard |
| [pairedKernel_bound](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Kernel.lean#L46-L85) | Standard |
| [fieldRow_im_zero](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Trig.lean#L20-L27) | Standard |
| [phase_nonneg](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Trig.lean#L29-L39) | Standard |
| [log_term_nonneg](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Trig.lean#L41-L69) | Standard |
| [zeta_product](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Trig.lean#L72-L93) | Standard |
| [continuation_boundary](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Horizontal.lean#L108-L116) | Standard |
| [field_cleared_one](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Boundary.lean#L22-L47) | Standard |
| [boundary_free](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Boundary.lean#L49-L58) | Standard |
| [sample_coe](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L28-L29) | Standard |
| [prime_slope_sum](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L31-L44) | Standard |
| [adjacent_prime_sum](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L46-L55) | Standard |
| [adjacent_slope](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L57-L63) | Standard |
| [adjacent_zero_sum](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Samples.lean#L65-L70) | Standard |
| [zeroTerm_bound](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L28-L39) | Standard |
| [zero_series](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L41-L52) | Standard |
| [arch_sum](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L64-L70) | Standard |
| [square_root_field](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L75-L96) | Standard |
| [fieldFourth_mono](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Formula.lean#L98-L106) | Standard |
| [gamma_diff](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L18-L22) | Standard |
| [gamma_slope_step](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L24-L43) | Standard |
| [factor_slope](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L47-L82) | Standard |
| [arch_difference](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L84-L104) | Standard |
| [paired_sample](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L108-L116) | Standard |
| [continuous_zero_of_moments](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Moments.lean#L59-L90) | Standard |
| [tent_cont](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L33-L35) | Standard |
| [paired_zero](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L37-L38) | Standard |
| [paired_nonneg](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L40-L45) | Standard |
| [tent_nonneg](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L47-L49) | Standard |
| [tent_sum](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L51-L71) | Standard |
| [tent_majorant](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L73-L96) | Standard |
| [tent_moment](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L134-L162) | Standard |
| [prime_compact_cont](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L167-L171) | Standard |
| [prime_compact_moment](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L174-L200) | Standard |
| [compact_recovery](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recover.lean#L26-L48) | Standard |
| [formula_real](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recover.lean#L59-L62) | Standard |
| [formula_of_moments](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recover.lean#L64-L71) | Standard |
| [root_countable](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L19-L28) | Standard |
| [compactZero_linear](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L35-L54) | Standard |
| [compactZero_bound](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L56-L61) | Standard |
| [paired_continuous](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L63-L71) | Standard |
| [compactZero_single](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L86-L100) | Standard |
| [compactZero_cont](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L102-L106) | Standard |
| [compactZero_interchange](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L108-L133) | Standard |
| [compact_spectral_eq](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L139-L142) | Standard |
| [moments_of_kernels](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Zeros.lean#L157-L173) | Standard |
| [O02_of_field_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L23-L26) | Standard |
| [O02_iff_field_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L28-L32) | Standard |
| [O02_iff_mean_levels](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L34-L38) | Standard |
| [lower_iff_prefix](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L45-L54) | Standard |
| [lower_of_effective](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L56-L59) | Standard |
| [O02_of_grh_and_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L61-L68) | Standard |
| [O02_iff_grh_via_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L70-L73) | Standard |
| [fieldFourth_of_formula](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L80-L84) | Standard |
| [lower_of_formulas](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L86-L90) | Standard |
| [O02_of_cofinal_formulas](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L94-L101) | Standard |
| [formulaData_of_samples](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L109-L112) | Standard |
| [O02_of_cofinal_samples](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L114-L120) | Standard |
| [order_of_hecke](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L128-L136) | Standard |
| [O02_of_cofinal_hecke](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L140-L148) | Standard |
| [O02_of_cofinal_kernels](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L152-L160) | Standard |
| [URH_of_field_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L162-L169) | Standard and RHAX00_FAMILY_DATA |
| [URH_of_grh_and_riesz](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L171-L178) | Standard and RHAX00_FAMILY_DATA |
| [URH_of_cofinal_formulas](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Estimates.lean#L180-L188) | Standard and RHAX00_FAMILY_DATA |
| [URH_of_galois_grh_direct](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/main.lean#L19-L26) | Standard and RHAX00_FAMILY_DATA |

</details>
