# Odd Steklov–Neumann minimization on the disk

[Left to Solve problem](https://lefttosolve.com/p/disk-minimization-conjecture-odd-stecklov-neumann) · [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/cd4476e06abe2d40772036019a0513e6e0d4b63c/statements/disk-minimization-conjecture-odd-stecklov-neumann.lean)

This map tracks the Lean development of the 26 December 2026 proof plan.
The upstream identifier spells the name `stecklov`. [Statement](Spine/Statement.lean)
keeps the definitions and the type of the original endpoint. It records that
type as a proposition. [main](main.lean) names it `SteklovOdd.Target` and
gives a conditional assembly. No proof of the whole conjecture is claimed.

## Current entry points

The aggregate target is `+main:leanArts` for `SteklovOdd`, on Leaner 1 with
Lean 4.33.0 and the locked local `NativeMathlib433`. Each module also has
a named target `+Spine.Module:leanArts`. Compatible artifacts remain on E.

For $0<α<1$ let $C(α)$ denote [`oddCosInf`](Spine/ProfileInf.lean), the
infimum of $E(g)/B_{I_α^2}(g)$ over finite real sums of the odd cosines
$g(x)=∑_ℓ a_ℓ\cos((2ℓ+1)x)$ with positive boundary mass. The symbol
$I_α^m$ denotes [`symArcs α m`](Spine/Statement.lean).

### Unconditional upper estimate

[`steklovEig_upper_oddCosInf`](Spine/ModeTrial.lean) gives, for $k+1=2r$ and $r≥1$,

$$σ_k(I_α^{2r}) ≤ r C(α).$$

The proof constructs the full real tuple from $h(x)=g(rx)$. Its entries
are $1$, $h$, $h\cos(jx)$ and $h\sin(jx)$ for $1≤j<r$. The two shifted
entries each have half the mass and half the energy of $h$. All distinct
entries are orthogonal for both forms. The proof approximates the infimum
directly with finite sums and requires no minimizer.

### Explicit bounds on the profile

Put $c(α)=α+\sin(πα)/π$. The [exact mass calculation](Spine/CosineBound.lean)
gives $πα+\sin(πα)$ for the first cosine on the two arcs. Its energy is $π$.
For $0<α<1$ the following estimates are unconditional.

$$α<c(α)≤F(α)≤\frac{1+2c(α)}{3}<1, \qquad F(α)=1/C(α).$$

$$σ_{2r-1}(I_α^{2r})≤r C(α)≤\frac{rπ}{πα+\sin(πα)}<\frac rα.$$

For the [upper bound](Spine/SharpProfile.lean) write $f=h+g$ with $h$ the
first cosine term. Let $H,T$ be the full-circle squared masses of $h,g$
and $B$ the squared mass of $f$ on the two arcs. The tail has frequencies at least three, so $E≥H+3T$. The
[weighted square](Spine/SharpDefect.lean) with $w=h+3g$ gives

$$(1+2c)(2h^2+cw^2)-9cf^2=2(h-cw)^2.$$

Integrate on the two arcs. The squared mass of $h$ there is $cH$, and
the integral of $w^2$ is at most $H+9T$. Thus $3B≤(1+2c)E$. This doubles
the deficit from one guaranteed by [the previous bound](Spine/ProfileGap.lean).

### Two-mode bounds

Use the first and third frequencies to split off
$h=(4/5)a_0\cos θ+(2/5)a_1\cos 3θ$ and put $g=f-h$. The
[energy estimate](Spine/WeightedHead.lean) is

$$π(4a_0^2/5+6a_1^2/5)+5\int_0^{2π}g^2 \le E(f).$$

A bound $B_t(h)≤Lπ(4a_0^2/5+6a_1^2/5)$ with $L>0$ therefore gives
$F(t)≤1/5+L$ by a [weighted square](Spine/BandMass.lean). Two choices give

- $F(t)≤1/5+4c(t)/5+(2/15)(t+\sin(3πt)/(3π))$ by the [trace bound](Spine/HeadTrace.lean).
- $F(t)≤1-(77/100)(1-c(t))$ when $1-c(t)≤1/50$, by the [mixed moment](Spine/MixedCosine.lean) and [quadratic estimate](Spine/EdgeUpper.lean).

A [third test](Spine/HeadSquare.lean) uses two linear inequalities and a
positive rational weight to give an upper estimate at a particular point.
Every [two-mode trial](Spine/TwoMode.lean) also gives a lower bound on $F$.

For $7/9≤t<1$ the [cubic lower bound](Spine/Penultimate.lean) and
[upper bound](Spine/EndpointFlat.lean) give

$$\frac{1001π^2}{8000}(1-t)^3 ≤ 1-F(t) ≤ \frac{π^2}{6}(1-t)^3.$$

In particular the left derivative at $1$ is zero. This uses no concavity assumption.

### Exact right endpoint asymptotic

Let $F_N$ denote the supremum of the mass-to-energy quotient for the
first $N$ odd cosines. The [relative error](Spine/RelativeBand.lean) is

$$0 ≤ F(t)-F_N(t) ≤ \frac{1-F_N(t)}{2N+1} \qquad (N≥1,\ 0<t<1).$$

Write $d=1/(2N+1)$, retain a fraction $1-d$ of the first $N$ modes,
and put the rest in the residual. The retained energy divided by $1-d$
plus the residual full-circle mass divided by $d$ is at most the original
energy, coefficient by coefficient.

For $t≥2/3$, [estimating the missing mass](Spine/MissingMass.lean)
gives the [finite bound](Spine/BandDeficit.lean)
$1-F_N(t)≥(1-2N(1-t))(1-c(t))$. Choosing $N$ as a function of $t$
and using the [relative estimate](Spine/EdgeSqueeze.lean) gives

$$(1-2\sqrt{1-t})(1-c(t)) ≤ 1-F(t) ≤ 1-c(t).$$

The [exact limit](Spine/CubicLimit.lean) and its
[consequence at a fixed offset](Spine/FixedOffset.lean) are

$$\lim_{t\uparrow 1}\frac{1-F(t)}{(1-t)^3}=\frac{π^2}{6},$$

$$\lim_{n\to\infty} n^3\left[2F(1-a/n)-F(1-(a+1)/n)-F(1-(a-1)/n)\right]=π^2a \quad(a>1).$$

The second limit proves eventual strictness at every fixed offset $a$.
The [uniform rate](Spine/EdgeRates.lean) below also permits offsets
growing with $n$.

### Interior concavity

[`oddCosRecip_concave_interior`](Spine/InteriorEndpoint.lean) gives
$\operatorname{ConcaveOn}_{\mathbb R}((0,1),F)$ without hypotheses. The same
module gives concavity and strict increase on $[0,1]$. Strict concavity of
the limiting profile would require a further argument.

**Finite approximation.** Set $a=πt/2$ and
$L_N(s)=\sum_{j<N}\cos^{2j+1}(s)/(2j+1)$. The folded kernel on the unit square is
$K_t(x,y)=L_N(a|x-y|)+L_N(a|x+y|)$. Its [odd Fourier weights](Spine/ScaleExpansion.lean)
are $2e_{N,i}/(2i+1)$, where $0≤e_{N,i}≤1$ and
$e_{N,i}\to1$ for each fixed $i$. The [coefficient recursion](Spine/ScaleWeights.lean)
proves both assertions. The [Gram representation](Spine/ScaleFeature.lean)
gives a finite-dimensional maximization problem. The [mass](Spine/ScaleMass.lean)
and [energy](Spine/ScaleEnergy.lean) identities recover each fixed finite trial.
Thus the [finite profiles converge pointwise](Spine/ScaleLimit.lean) to $F$.

**Order of the kernels.** For $0<t≤u<b<1$ and sufficiently large $N$ depending
only on $b$, the function $s↦L_N(πus/2)-L_N(πts/2)$ decreases on $[0,2]$.
This follows from the [monotonicity](Spine/ScaleSlope.lean) of
$-sL_N'(s)=s(1-\cos^{2N}s)/\sin s$ on $(0,πb)$.
[Reflection across a midpoint](Spine/FoldOrder.lean) proves that a decreasing
kernel, even a signed one, sends nonnegative decreasing profiles to decreasing
functions after folding. The [lower bound](Spine/ScaleGap.lean)
$K_t≥2\cos^2(a)>0$ also preserves nonnegativity.

**Order of the endpoint values.** Let $A,B$ be the two integral operators
at $t,u$. The [cone maximum](Spine/ConeMaximum.lean) produces normalized
nonnegative decreasing eigenfunctions $g,h$. A [maximum ratio argument](Spine/FeatureDominance.lean)
shows that their eigenvalues $p,q$ are the unrestricted maxima. Then $p≥q$,
and $(A-B)h$ is increasing. Put $c=h(1)/g(1)$ and $Dw=(Aw-Aw(1))/p$.
The residual $(1-D)(h-cg)$ is nonnegative and decreasing.
On this cone $J(w)=\int_0^1 gw$ satisfies $0≤J(Dw)≤rJ(w)$ for some $r<1$.
[Iteration](Spine/ConeEndpoint.lean) gives $c≤J(h)≤1$. Thus
$qh(1)^2/2≤pg(1)^2/2$.

**Passage to the limit.** The finite profile has value $tp/2$ at $t$.
Holding a maximizing coefficient vector fixed gives a [differentiable lower
support](Spine/FeatureTrial.lean) with derivative $pg(1)^2/2$. These derivatives
are ordered. The [secant lemma](Spine/LowerTangents.lean) therefore yields
[concavity on $(0,b)$](Spine/ScaleProfile.lean) for all sufficiently large $N$.
Every interior triple lies in such an interval. Its secant inequality passes
to the pointwise limit.

### Quantitative comparisons

The full profile $F$ is [monotone](Spine/ProfileOrder.lean) and
[continuous](Spine/BandContinuity.lean) on $[0,1]$, with $F(0)=0$ and
$F(1)=1$. On this closed interval the [modulus](Spine/BandHolder.lean) is
$|F(y)-F(x)|≤2\sqrt{|y-x|}$. These results require no concavity.

For $0<x<z<1$, strict midpoint comparison
$F(x)+F(z)<2F((x+z)/2)$ holds under any one of these conditions.

| Condition | Lean module |
|---|---|
| $x+z≥1$ and $z-x≥1/2$ | [WideMidpoint](Spine/WideMidpoint.lean) |
| $x+z≥1$ and $x≤1/π-1/6$ | [MidpointRegion](Spine/MidpointRegion.lean) |
| $10(1-z)≤1-x$ | [EndpointChord](Spine/EndpointChord.lean) |
| $x≥2/5$ and $3(1-z)≤1-x$ | [EndpointChord](Spine/EndpointChord.lean) |
| $x≥7/9$ and $2(1-z)≤1-x$ | [Penultimate](Spine/Penultimate.lean) |
| $(1-x)^5≤((z-x)/2)^4$ | [GrowingEdge](Spine/GrowingEdge.lean) |

The penultimate row gives a gap of at least $π^2(1-x)^3/8000$. In fact
$F(x)+F(z)+π^2(1-x)^3/8000≤2c((x+z)/2)$. The proof uses
[cubic sine bounds](Spine/SineCubic.lean) and the [factorization](Spine/PenultimateCubic.lean)
$3(r^3+s^3)-(r+s)^3=(r-2s)(2r-s)(r+s)$ for $r=π(1-x)$, $s=π(1-z)$.
Thus the [first basis vector](Spine/FirstVector.lean) at the midpoint suffices
with zero tolerance, even when the outer vectors have different dimensions.

For the last row put $s=1-x$ and $h=(z-x)/2$. The key estimate is
$h^2≥s^2\sqrt{s}$. Since $(s-h)^2+3h^2<s^2$, the two outer deficits
exceed twice the middle first-cosine deficit in sum. Here too the first
basis vector works with zero tolerance. At $x=i/n$, $h=1/n$ this
[proves strictness](Spine/GrowingEdge.lean) for all interior triples
with $(n-i)^5≤n$.

The [last triple](Spine/LastTriple.lean) is strict on every grid $n≥4$.
The [penultimate triple](Spine/Penultimate.lean) is strict for every $n≥18$.
All fifteen adjacent interior triples through $n=8$ are now
[proved](Spine/EighthGrid.lean). For the ten triples outside the last
position, the table gives strict lower bounds on
$2F((i+1)/n)-F(i/n)-F((i+2)/n)$.

| Grid $n$ | Start $i$ | Middle coefficients in odd frequency order | Gap | Proof |
|---|---|---|---|---|
| 5 | 1 | (5, 1) | $11/420$ | [Fifths](Spine/FifthPair.lean) |
| 6 | 1 | (5, 1) | $1/40$ | [Sixths](Spine/SixthPair.lean) |
| 6 | 2 | (5, 1) | $1/80$ | [Sixths](Spine/SixthPair.lean) |
| 7 | 1 | (31, 8) | $1/20000$ | [Left seventh](Spine/SeventhLeft.lean) |
| 7 | 2 | (5, 1) | $1/400$ | [Central sevenths](Spine/SeventhPair.lean) |
| 7 | 3 | (9, 1) | $1/80$ | [Central sevenths](Spine/SeventhPair.lean) |
| 8 | 1 | (29, 8, 3) | $1/400$ | [Left eighth](Spine/EighthLeft.lean) |
| 8 | 2 | (5, 1) | $1/150$ | [Middle eighths](Spine/EighthMiddle.lean) |
| 8 | 3 | (7, 1) | $1/320$ | [Middle eighths](Spine/EighthMiddle.lean) |
| 8 | 4 | (13, 1) | $1/200$ | [Middle eighths](Spine/EighthMiddle.lean) |

The first eighths triple uses the [three-mode formula](Spine/ThreeMode.lean)
and [eighth-angle bounds](Spine/EighthSine.lean).
The sevenths use [rational enclosures](Spine/SeventhSine.lean) for the sines.
The [small-grid](Spine/SmallGrids.lean), [sevenths](Spine/SeventhGrid.lean)
and [eighths](Spine/EighthGrid.lean) proofs also provide one middle witness for all outer vectors at each triple.
The general theorem supplies the non-strict comparison on every grid.

### Equivalent finite-dimensional tests

Let $Q_N(t,v)$ be the [explicit quotient](Spine/BandMatrix.lean) on
$N$ real coefficients and let $F_N(t)=\sup_v Q_N(t,v)$. The
[Gram entries](Spine/BandGram.lean) are sums of two integrated cosines.
Their zero-frequency value is treated separately. The [uniform bound](Spine/BandApprox.lean)
$0≤F(t)-F_N(t)≤1/(2N+1)$ also follows from the relative error estimate
for $0<t<1$ and $N≥1$.
In dimension one the [exact profile](Spine/CosineConcave.lean) is $c$,
which is strictly concave.

[`oddCosRecip_concave_iff_inner`](Spine/GrowingGrid.lean) reduces
interior concavity to the following requirement for arbitrarily large
integers $n$. Set $N=n^3$. For each $1≤i≤n-5$ with $(n-i)^5>n$ and every pair of vectors
$v,w$ in $\mathbb R^N$, find a vector $u$ in that space with

$$Q_N(i/n,v)+Q_N((i+2)/n,w)<2Q_N((i+1)/n,u)+1/N.$$

The [witness argument](Spine/MatrixWitness.lean) uses a strict margin
so it needs no maximizing vector. A passing grid gives a bound of
$2/n^3$ for the second differences of $F$. Subtracting $t^2/n$ from
$F(t)$ cancels this error exactly. The resulting [discrete secants](Spine/DiscreteSecant.lean)
pass to arbitrary triples by [continuity](Spine/MeshConcavity.lean).
The [general theorem](Spine/InteriorEndpoint.lean) now gives
`uniformGridPass_all` and `gridPass_all`. For each triple on every grid,
a single middle vector works for all pairs of outer vectors.

### Conditional comparison and exact statement

The [main](main.lean) route uses the proved ordinary concavity theorem.
The original strictly concave entry points are preserved.
The proof extends the secant inequalities to zero and one using the
explicit bounds. If the supporting intercept is zero, a positive
perturbation gives strictly increasing cuts. Taking the sharp scalar
bound over all larger denominators removes that perturbation.

| Entry | Inputs beyond the set and index conditions | Conclusion |
|---|---|---|
| [`oddCosRecip_concaveOn_closed`](Spine/InteriorConcavity.lean) | Interior concavity | Concavity on the closed interval. The same file gives a positive lower bound on each interior secant slope. |
| [`reflectedBound_of_mirror`](Spine/MirrorBound.lean) | Measurability and `MirrorInequality Γ` | `ReflectedBound` with a concrete energy density for each polynomial. |
| `profile_lower` | Closed-interval concavity and `ProfileReflection` | $r C(α)≤σ_k(Γ)$ for $k+1=2r$. |
| `profile_symmetric_scaling_of_concave` | Same two inputs | $σ_k(I_α^{2r})=r σ_1(I_α^2)$ including $r=1$. |
| `profile_comparison_of_reflection` | `ProfileReflection` | Symmetric arcs minimize the odd eigenvalue. Equality fixes its value. |
| `target_of_mirror_and_rigidity` | The two obligations below | The original comparison and rigidity up to both null differences. |
| `profile_comparison_of_rational_excess` | `RationalExcessBound` | Comparison for all admissible sets at real fractions. |
| `target_of_rational_excess_and_rigidity` | `RationalExcessBound` and equality rigidity | The exact original target. |
| `profile_comparison_of_finite_excess` | `FiniteExcessBound` | Comparison via finite tests with rational inputs and witnesses. |
| `target_of_finite_excess_and_rigidity` | `FiniteExcessBound` and equality rigidity | The exact original target. |
| `profile_comparison_of_finite_core` | `FiniteCoreBound` | Comparison after the degree and mass exclusions. |
| `target_of_finite_core_and_rigidity` | `FiniteCoreBound` and equality rigidity | The exact original target. |
| `target_of_inner_grids` | The reduced finite-vector test on arbitrarily large grids, plus reflection and rigidity | The same exact target. |

Two proof obligations remain on this route.

1. Prove [`MirrorInequality`](Spine/MirrorBound.lean) for each admissible set. For the even pullback of a zero-mean trace on a sector with $0<t≤1$, its weighted squared mass must be at most $2F(t)$ times the original sector energy. [Full sectors](Spine/HalfSector.lean) and [empty sectors](Spine/EmptySector.lean) are proved. Only positive fractions below one remain.
2. Prove that attaining $r C(α)$ forces a rotation of the symmetric set up to null sets.

### Finite cosine reduction of the mirror inequality

For a sector $(a,b)$ put $l=(b-a)/π$. The rescaled boundary trace
$f(x)=p(a+lx)$ has cosine coefficients $c_n=(2/π)∫_0^π f(x)\cos(nx)\,dx$
for $n≥1$. The [projection bound](Spine/HalfTrace.lean) is unconditional.

$\frac{π}{2}\sum_{n=1}^N n c_n^2 ≤ \int_a^b \operatorname{angularEnergy}(p,y)\,dy.$

The [radial derivative and angular integration by parts](Spine/HalfHarmonic.lean)
give a [flux inequality](Spine/HalfFlux.lean) by a square completion and the
two [Bessel bounds](Spine/HalfBessel.lean). [Changing the order of integration](Spine/HalfRays.lean)
recovers the exact sector energy. The argument permits arbitrary cuts.
[Uniform approximation](Spine/HalfDensity.lean) and [least squares](Spine/HalfProjection.lean)
give arbitrarily small projection error. A [weighted mean correction](Spine/HalfWeight.lean)
then [transfers finite estimates](Spine/HalfTransfer.lean) to the original trace.
In particular, [`mirror_full`](Spine/HalfSector.lean) handles $t=1$.

**Sufficient open test.** Let $r$ be rational with $0<r<1$, $N≥2$,
$g(x)=\sum_{n=1}^N v_n\cos(nx)$, and $E=(π/2)\sum_{n=1}^N n v_n^2$.
The coefficients are real. Seek $d∈\mathbb R$ and $q≥0$ such that

$πrq+\int_0^π\max\{(g(x)-d)^2-q,0\}\,dx≤F(r) E.$

[`RationalExcessBound`](Spine/HalfRational.lean) asks for this only when
$F(r)E$ is strictly less than both $(π/2)\sum v_n^2$ and $πr(\sum|v_n|)^2$.
The [two thresholds](Spine/HalfScreen.lean) cover the other cases.
The [first cosine](Spine/HalfFirst.lean), [single higher modes and high-frequency tails](Spine/HalfHigh.lean)
have direct weighted estimates.

For any density $0≤w≤1$ of mass $πt$ with $t≤r$, the excess expression
bounds its weighted variance. Use the [weighted mean](Spine/HalfMean.lean)
as a fixed optimal center and approach $t$ by rationals from above.
Continuity of $F$ then gives the sharp real-fraction bound.
The [implication](Spine/HalfReduction.lean) to `MirrorInequality` is proved.
The general mixed-mode inequality remains open. The reverse implication
is not needed for this route.

### Two exact density cases and the remaining finite test

For $g(x)=∑_{j=1}^N v_j\cos(jx)$ write $E=(π/2)∑ jv_j^2$ and $F(t)=$
`oddCosRecip t`. The [interval estimate](Spine/IntervalTrace.lean) gives
$∫_a^b(g-d)^2≤((b-a)/π)E$ for the interval mean $d$, whenever
$0≤a<b≤π$. This uses the full-density trace bound on that sector and the
[half-period energy identity](Spine/SeriesEnergy.lean).

Take instead $A_t=[0,πt/2]∪[π-πt/2,π]$ and let $E_e$ be the energy of
$∑_{j≥1} v_{2j}\cos(jx)$, with the frequencies halved. The
[reflection identity](Spine/TailParity.lean) cancels the cross term. The
[odd-mode estimate](Spine/OddTail.lean) bounds the odd part. The even part
uses the interval result on $[0,πt]$. The [result](Spine/TailBound.lean)
for some $d$ is

$∫_{A_t}(g-d)^2 + (2F(t)-t)E_e ≤ F(t)E.$

This is strict in the original estimate when $E_e>0$ because $F(t)>t$.
Both [indicator weights](Spine/IntervalWeights.lean) satisfy
[`HalfEstimate`](Spine/WeightBounds.lean) with arbitrary coefficients.
For general weights the [threshold argument](Spine/TailThreshold.lean)
also covers [decreasing odd series and a two-mode region](Spine/SeriesScreen.lean),
and [decreasing mixtures with a bounded change of center](Spine/TailBalance.lean).

**Open WX01 test.** [`FiniteExcessBound`](Spine/FiniteExcess.lean) asks for
every rational $0<r<1$, $N≥2$, $v∈ℚ^N$ with $v_1=1$, and rational $ε>0$,
a rational shift $d$, a nonnegative rational threshold $q$, a positive
mesh size $n$ and a finite rational odd-cosine vector $b$ with positive energy.
Put $h=π/n$, $L=2(∑|v_j|+|d|)∑j|v_j|$. The strict test is

$πrq+h∑_{i=0}^{n-1}(\max\{(g(ih)-d)^2-q,0\}+Lh) < R_r(b)E+ε,$

where $R_r$ is [`matrixRatio`](Spine/BandMatrix.lean) with explicit
[sine entries](Spine/BandGram.lean). Each instance uses finite sums and
real trigonometric values. The family has no fixed dimension or mesh bound.

The [upper sum](Spine/SampledExcess.lean) differs from the exact excess by
at most $2πLh$. [Rational odd vectors](Spine/MatrixDensity.lean) approach
$F(r)$ from below. Thus the finite test is equivalent to the
[screened countable test](Spine/CountableExcess.lean). Homogeneity and
[continuity of the centered mass](Spine/CenterContinuity.lean) extend the
[comparison](Spine/CountableTransfer.lean) to every real vector, including
ones with vanishing first coefficient. The implication from
[`RationalExcessBound`](Spine/ExcessApprox.lean) to the countable test is
also proved.

In [main](main.lean), `profile_comparison_of_finite_excess` assumes the
finite test. `target_of_finite_excess_and_rigidity` also requires the WX02
rotation statement for equality. Both inputs remain open. No equivalence
between the disk conjecture and the finite test is asserted.

### WX01 after the two-mode estimate

[`finiteExcess_two`](Spine/PairAll.lean) provides the requested finite
witnesses for **every** $a\cos x+b\cos(2x)$ and every $0<t<1$.
It allows arbitrary real coefficients, including $a=0$. The corresponding
weighted variance bound `HalfWeight.pair_mass` holds for all admissible
half-period densities. The proof uses [two trial bounds](Spine/PairAnchors.lean)
and [concavity](Spine/PairRegions.lean) to select three ranges.

| Fraction | Estimate for the normalized trace $g=\cos x+b\cos(2x)$ |
|---|---|
| $t≤1/3$ | [The squared oscillation](Spine/PairSmall.lean) is at most $4(1+2b^2)$. Center at the midpoint of the range. |
| $1/3≤t≤3/5$ | [Reflect twice](Spine/PairMiddle.lean) at threshold $1/2$ to bound the excess by $πt/2+1/2+(1+3π/8)b^2$. |
| $3/5≤t$ | For $b^2≥1/10$ the full mass suffices. Otherwise the [cutoff correction](Spine/PairLayer.lean) costs at most $6b^2/5$ in addition to the second cosine's full squared norm. |

For any length $N$, write $A=t+\sin(πt)/π$ and
$C=\sin(πt)(1+\cos(πt))/π$. [Adding the third cosine](Spine/FirstMargin.lean)
gives $F(t)≥A+C^2/3>A$. Let $U$ be the unweighted squared norm of the
remainder after dropping the first mode and $D$ its energy. If
$(1-A)U≤(F(t)-A)D$, [orthogonality](Spine/BlockEstimate.lean) gives
[finite witnesses](Spine/Separated.lean) with no coefficient-size restriction.
A separate [perturbation bound](Spine/TracePerturb.lean) controls small $U$.

The [odd reciprocal trial](Spine/HarmonicTrial.lean) gives $F(t)/t→+∞$
as $t→0^+$. A [harmonic-sum comparison](Spine/HarmonicProduct.lean)
makes the exclusion quantitative. [Every vector](Spine/ShortMass.lean)
of length $N≥1$ satisfies the finite test when $48N^3t≤1$.

The equivalence [`finiteExcess_iff_core`](Spine/FiniteCore.lean) leaves
only $N≥3$ with a nonzero frequency above two, $48N^3t>1$, and the
explicit inequalities in `CoreTrace`. The open proposition is
`FiniteCoreBound`. The [disk assembly](main.lean) also requires the
rotation statement at equality.

## Profile and reflection modules

| Computation | Modules |
|---|---|
| Common frequencies, continuous periodic energy and polar integral of squares | [AngularDefs](Spine/AngularDefs.lean), [AngularPositive](Spine/AngularPositive.lean) |
| Integral over a whole period equals the Fourier energy | [AngularTotal](Spine/AngularTotal.lean) |
| Affine reflection, empty sectors and normalized local estimate | [AngularTransport](Spine/AngularTransport.lean), [EmptySector](Spine/EmptySector.lean), [MirrorBound](Spine/MirrorBound.lean) |
| First cosine and closed upper bound | [CosineWindow](Spine/CosineWindow.lean), [CosinePrimitive](Spine/CosinePrimitive.lean), [CosineBound](Spine/CosineBound.lean) |
| First-frequency loss and the higher-frequency estimate | [CosineFraction](Spine/CosineFraction.lean), [CosineTail](Spine/CosineTail.lean), [MassDefect](Spine/MassDefect.lean), [ProfileGap](Spine/ProfileGap.lean) |
| Monotonicity and endpoint extension | [ProfileOrder](Spine/ProfileOrder.lean), [InteriorConcavity](Spine/InteriorConcavity.lean) |
| Supporting lines and the limiting comparison | [WeakSupport](Spine/WeakSupport.lean), [WeakLower](Spine/WeakLower.lean) |

## Upper trial modules

| Computation | Modules |
|---|---|
| Arc periodicity, dilation and exact volume | [ArcRotation](Spine/ArcRotation.lean), [SymVolume](Spine/SymVolume.lean) |
| Finite shifted polynomials and evaluation | [ModeDefs](Spine/ModeDefs.lean), [ModeEval](Spine/ModeEval.lean) |
| Fourier cancellation and the mass matrix | [FourierCancel](Spine/FourierCancel.lean), [WeightedProducts](Spine/WeightedProducts.lean), [ModeMass](Spine/ModeMass.lean), [ConstantMode](Spine/ConstantMode.lean) |
| Frequency separation and the energy matrix | [ModeEnergy](Spine/ModeEnergy.lean) |
| Dimension, orthogonality and the min–max bound | [ModeGram](Spine/ModeGram.lean), [ModeTrial](Spine/ModeTrial.lean) |
| Two-arc infimum, full-circle normalization and support | [ProfileInf](Spine/ProfileInf.lean), [FullCosine](Spine/FullCosine.lean), [ProfileBounds](Spine/ProfileBounds.lean), [SecantSupport](Spine/SecantSupport.lean) |

## Precompilation map

| Route | Named targets | Result in source |
|---|---|---|
| BX01 · quotient | [TrialBounds](Spine/TrialBounds.lean), [TrialContinuity](Spine/TrialContinuity.lean) | The union of the supports controls every linear combination. Continuity on the coefficient sphere gives bounded trial values. |
| BX01 · nonempty family | [TrialExistence](Spine/TrialExistence.lean) | `TrialInjective.transfer` uses finitely many zeros of a nonzero analytic trace on a compact period. One upper trial at tolerance 1 works on the competitor as well. |
| BX02–BX05 · scalar estimates | [Inventory](Spine/Inventory.lean), [Resolvent](Spine/Resolvent.lean), [Concavity](Spine/Concavity.lean) | Signature checks, scalar gap and curvature implications, and a strict tangent with positive intercept. The operator estimates here are hypotheses. The finite-kernel argument above proves ordinary concavity independently. |
| BX06 · density and cuts | [PeriodDensity](Spine/PeriodDensity.lean), [WeightedCuts](Spine/WeightedCuts.lean), [CutTools](Spine/CutTools.lean) | The half-open indicator is lifted periodically. Inverting its affine weighted primitive gives continuous strictly increasing cuts and the exact sector cost. |
| BX06 · common zero | [MovingCuts](Spine/MovingCuts.lean), [TraceMoments](Spine/TraceMoments.lean), [Determinant](Spine/Determinant.lean) | A step cycles the moment rows, including the wraparound row. Parity gives a single nonzero coefficient vector. Its row sums are the actual integrals of the combined trial. |
| BX06 · local to global | [SectorPartition](Spine/SectorPartition.lean), [ReflectedTrials](Spine/ReflectedTrials.lean), [Lower](Spine/Lower.lean) | Periodic sums recover both total mass and energy. The reflected estimate gives `SectorEstimate` for the moving moments. |
| BX07 · upper trials | [Modulation](Spine/Modulation.lean), [MassPair](Spine/MassPair.lean), [EnergyPair](Spine/EnergyPair.lean), [DiagonalTrials](Spine/DiagonalTrials.lean) | `symmetric_upper_trials` reduces the uniform Rayleigh bound and injectivity to pairwise tests on a real tuple. |
| BX08–BX09 · equality and target | [Sector](Spine/Sector.lean), [main](main.lean) | `sectorRigidity` is a finite equality lemma with strictly positive sector energies. The final rotation remains an explicit input. |

The additional simplicity assertion BX10 lies outside the requested statement.
The 27 signature checks in [Inventory](Spine/Inventory.lean) and
[TrialTools](Spine/TrialTools.lean) are lookup aids. A native work check
does not certify the conjecture.

## Native work records

The [round 11 aggregate](https://github.com/randogelist/test/actions/runs/51904137555/job/160474301553) finished with exit 0 and zero warnings
at [7c597b03](https://github.com/randogelist/attack-on-stokes/tree/7c597b0346a3a771692e015676fea25467e96298/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/71790b80d8bd8f7ac6bfe324daf8d4514055dcac/requests/steklov-cubic-e01-7c597b03-r1.json)
selected `+main:leanArts` on `leaner-e-01`. The aggregate completed 3,268
build jobs with compatible cached dependencies. The source now has
220 reachable Lean files, 15,537 lines and 731 public theorems.
Round 11 adds 29 modules, 1,848 lines and 75 public theorems.
Lean reported only `propext`, `Classical.choice` and `Quot.sound` on the
printed declarations, including `finiteExcess_two`,
`finiteExcess_iff_core` and `target_of_finite_core_and_rigidity`.
The last theorem has two explicit hypotheses.

The [round 10 aggregate](https://github.com/randogelist/test/actions/runs/51902063006/job/160467675616) finished with exit 0 and zero warnings
at [3841f495](https://github.com/randogelist/attack-on-stokes/tree/3841f4959ac1023e9600043790013caa528934db/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/4e1ab17c4e0c9ca06da7620454495e355635ce7a/requests/steklov-finite-e01-3841f495-r2.json)
selected `+main:leanArts` on `leaner-e-01`. The aggregate completed 3,239
build jobs with compatible cached dependencies. The source now has
191 reachable Lean files, 13,689 lines and 656 public theorems.
Round 10 adds 26 modules, 1,752 lines and 72 public theorems.
Lean reported only `propext`, `Classical.choice` and `Quot.sound` on the
printed declarations, including `halfSeries_tail_deficit`,
`finiteExcess_iff_countable` and `target_of_finite_excess_and_rigidity`.
The last theorem has two explicit hypotheses.

The [round 9 aggregate](https://github.com/randogelist/test/actions/runs/51899639911/job/160459917677)
finished with exit 0 and zero warnings at [02445044](https://github.com/randogelist/attack-on-stokes/tree/024450445b1decd1c35af57dc4620d893ff09f8f/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/5550c6d7c44d23539866fdc289cf7bb9760534ce/requests/steklov-mirror-e01-02445044-r3.json)
selected `+main:leanArts` on `leaner-e-01`. The aggregate completed 3,213 build
jobs using compatible cached dependencies. Lean reported only `propext`,
`Classical.choice` and `Quot.sound` for `mirror_full`, `mirrorInequality_of_rational`
and `target_of_rational_excess_and_rigidity`. The latter two declarations have
explicit hypotheses. All 165 files are reachable from `main`. The source has
11,937 Lean lines, 584 public theorems, 127 private lemmas and 27 signature
checks. Round 9 adds 21 modules, 1,412 lines and 68 public theorems.

The [interior endpoint check](https://github.com/randogelist/test/actions/runs/51897513055/job/160453092654)
finished with exit 0 and zero warnings at [fc0522b1](https://github.com/randogelist/attack-on-stokes/blob/fc0522b1e14accba5ea75898ba149c02e11ca1e9/SteklovOdd/Spine/InteriorEndpoint.lean).
Lean reported only `propext`, `Classical.choice` and `Quot.sound` for
`SteklovOdd.oddCosRecip_concave_interior`.

The [round 8 aggregate](https://github.com/randogelist/test/actions/runs/51897661908/job/160453576177)
also finished with exit 0 and zero warnings at [bdfeb8d1](https://github.com/randogelist/attack-on-stokes/tree/bdfeb8d1c35f0b450a6dc6ca4711de5e0c6761c2/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/4b30d7f423ef7edf88544cfb27577f712281d97f/requests/steklov-closed-e01-bdfeb8d1-r1.json)
selected `+main:leanArts` on `leaner-e-01`. The aggregate completed 3,189 build
jobs, reusing compatible dependencies. All 144 Lean files are reachable from
`main`. They contain 10,525 lines, 516 public theorems, 108 private lemmas and
27 signature checks. This adds 26 modules, 2,148 lines and 83 public theorems.

The round 7 [native build](https://github.com/randogelist/test/actions/runs/51895415017/job/160446394810)
finished with exit code 0 and no Lean warnings at [388e4e38](https://github.com/randogelist/attack-on-stokes/tree/388e4e38171996bcc99cf0270047f75b2b358e81/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/75f5998ad0fb492c06495b8002957b09c2d8f2a6/requests/steklov-growing-e01-388e4e38-r1.json)
selected `+main:leanArts` on `leaner-e-01`. This revision contains 118 Lean
files, 8,377 lines, 433 public theorems, 64 private lemmas and 27 signature
checks. It adds 14 modules, 898 lines and 39 public theorem declarations over round 6.
One of these declarations exposes the existing cutoff lemma.
The aggregate completed 3,163 build jobs, with 8 targets rebuilt and compatible
dependencies reused. All 118 Lean files are reachable from `main`.

| Earlier work check | Native result |
|---|---|
| [Eighths, cubic limit and fixed offsets](https://github.com/randogelist/test/actions/runs/51895247182/job/160445862838) | Leaner 1, exit 0. The missing-mass integral was rewritten with explicit integrands after the [relative band check](https://github.com/randogelist/test/actions/runs/51895089772/job/160445343183) returned exit 1. |
| [Three modes and central eighths](https://github.com/randogelist/test/actions/runs/51894909342/job/160444763121) | Leaner 1, exit 0. Subsequent builds removed three tactic warnings. |
| [Full grids through seven](https://github.com/randogelist/test/actions/runs/51893888144/job/160441469605) | Leaner 1, exit 0 at [b2e5351e](https://github.com/randogelist/attack-on-stokes/tree/b2e5351e7a95261bd0910543b0b1d5435b9f80d4/SteklovOdd). |
| [Two linear tests for the two-mode bound](https://github.com/randogelist/test/actions/runs/51893735898/job/160441023685) | Leaner 1, exit 0. |
| [Penultimate triples, endpoint derivative and full grids through six](https://github.com/randogelist/test/actions/runs/51893476554/job/160440158685) | Leaner 1, exit 0. |
| [Weighted modes and sixths](https://github.com/randogelist/test/actions/runs/51893173031/job/160439192805) | Leaner 1, exit 0. Fixed two local-definition rewrites and removed three unused simplifier arguments from the [first attempt](https://github.com/randogelist/test/actions/runs/51892748223/job/160437841261). |
| [Last triple on every grid](https://github.com/randogelist/test/actions/runs/51891560202/job/160434023690) | Leaner 1, exit 0 at [26d1b662](https://github.com/randogelist/attack-on-stokes/tree/26d1b6621dc4919d7c488fea8948651d3c0b1921/SteklovOdd). |
| [Right endpoint and cofinal criterion](https://github.com/randogelist/test/actions/runs/51891435756/job/160433626936) | Leaner 1, exit 0. Two deprecated names were updated for the final build. |
| [Finite grid formulation](https://github.com/randogelist/test/actions/runs/51890983519/job/160432184958) | Leaner 1, exit 0. |
| [Discrete secants and quantitative modulus](https://github.com/randogelist/test/actions/runs/51890742803/job/160431426387) | Leaner 1, exit 0. |
| [Continuity and finite matrix](https://github.com/randogelist/test/actions/runs/51890610026/job/160431007047) | Leaner 1, exit 0. |
| [Truncation error and Gram entries](https://github.com/randogelist/test/actions/runs/51890475063/job/160430558632) | Leaner 1, exit 0. |
| [Finite bands and variation](https://github.com/randogelist/test/actions/runs/51890313725/job/160430045659) | Leaner 1, exit 0. |
| [First two-sided profile bounds](https://github.com/randogelist/test/actions/runs/51889571218/job/160427670687) | Leaner 1, exit 0 at [7c6a312e](https://github.com/randogelist/attack-on-stokes/tree/7c6a312e8dcdf69495e7835d46bfc3c5a008a243/SteklovOdd). |
| [Reflected inequality and cosine bound](https://github.com/randogelist/test/actions/runs/51889173860/job/160426383605) | Leaner 1, build exit 0. |
| [Radial energy, weak lower bound and order](https://github.com/randogelist/test/actions/runs/51888903912/job/160425544471) | Leaner 1, build exit 0. |
| [Angular coefficients, transport and supports](https://github.com/randogelist/test/actions/runs/51888751362/job/160425036095) | Leaner 1, build exit 0. |
| [Finite cosine profile](https://github.com/randogelist/test/actions/runs/51886563823/job/160418081488) | Leaner 1, build exit 0 at [4ca4aa27](https://github.com/randogelist/attack-on-stokes/tree/4ca4aa275678eabe35f481984a9333b5a16f8f5f/SteklovOdd). |
| [Earlier four-input reduction](https://github.com/randogelist/test/actions/runs/51885168766/job/160413628912) | Leaner 1, build exit 0 at [7a158875](https://github.com/randogelist/attack-on-stokes/tree/7a15887556df810e6823e4ae9c38309803bb1bcb/SteklovOdd). |
| [Initial aggregate](https://github.com/randogelist/test/actions/runs/51883169203/job/160407152331) | Leaner 1, build exit 0. The unused finiteness hypothesis on `sectorCost` is removed in this revision. |
| [Trial tools](https://github.com/randogelist/test/actions/runs/51883626996/job/160408660525) | Leaner 1, build exit 0 at [2f19bf21](https://github.com/randogelist/attack-on-stokes/tree/2f19bf21bd6e49aaac60b5ff38052d1e6a30cb9f/SteklovOdd). |
| [Earlier combined target](https://github.com/randogelist/test/actions/runs/51883858135/job/160409411717) | Leaner 1, build exit 0 at [bacdd0e2](https://github.com/randogelist/attack-on-stokes/tree/bacdd0e2c2d807b0179b7b2ff2df6f3c3dffeafa/SteklovOdd). |
| [Periodic partition](https://github.com/randogelist/test/actions/runs/51884674931/job/160412028070) | Leaner 1, build exit 0 for `+Spine.SectorPartition:leanArts` at [93a20593](https://github.com/randogelist/attack-on-stokes/tree/93a2059389de4b58ef2ba71dd8d369676120e4fe/SteklovOdd). |
| [Comparison and pairwise tests](https://github.com/randogelist/test/actions/runs/51885006837/job/160413085475) | Leaner 1, build exit 0 for `+main:leanArts` at [b4589b71](https://github.com/randogelist/attack-on-stokes/tree/b4589b713d48fbee4db0639e0cb90f2537f8a730/SteklovOdd). This predates `target_of_reflected_orthogonal`. |

See [NOTICE-OMA](NOTICE-OMA) for statement provenance.
