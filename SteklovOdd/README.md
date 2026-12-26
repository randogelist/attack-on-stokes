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

### Interior concavity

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

In particular [`oddCosRecip_last_midpoint`](Spine/LastTriple.lean) proves
the strict inequality on the last three interior grid points for every
$n≥4$. The case $n=4$ uses the quarter points. For $n≥5$ the last row
of the table applies. General interior concavity is still open.

### Equivalent finite-dimensional tests

Let $Q_N(t,v)$ be the [explicit quotient](Spine/BandMatrix.lean) on
$N$ real coefficients and let $F_N(t)=\sup_v Q_N(t,v)$. The
[Gram entries](Spine/BandGram.lean) are sums of two integrated cosines.
Their zero-frequency value is treated separately. The [error bound](Spine/BandApprox.lean)
is $0≤F(t)-F_N(t)≤1/(2N+1)$ for $0<t<1$ and $N≥1$.
In dimension one the [exact profile](Spine/CosineConcave.lean) is $c$,
which is strictly concave.

[`oddCosRecip_concave_iff_remaining`](Spine/LastTriple.lean) reduces
interior concavity to the following requirement for arbitrarily large
integers $n$. Set $N=n^3$. For each $1≤i≤n-4$ and every pair of vectors
$v,w$ in $\mathbb R^N$, find a vector $u$ in that space with

$$Q_N(i/n,v)+Q_N((i+2)/n,w)<2Q_N((i+1)/n,u)+1/N.$$

The [witness argument](Spine/MatrixWitness.lean) uses a strict margin
so it needs no maximizing vector. A passing grid gives a bound of
$2/n^3$ for the second differences of $F$. Subtracting $t^2/n$ from
$F(t)$ cancels this error exactly. The resulting [discrete secants](Spine/DiscreteSecant.lean)
pass to arbitrary triples by [continuity](Spine/MeshConcavity.lean).
The tests quantify over real vectors and unbounded grid sizes. A check
at one fixed size cannot establish concavity. The first remaining triple
on the grid $n=5$ is $(1/5,2/5,3/5)$.

### Conditional comparison and exact statement

The original strictly concave entry points are preserved. The new
[main](main.lean) route uses ordinary concavity on the open interval.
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
| `target_of_mirror` | The three obligations below | The original comparison and rigidity up to both null differences. |
| `target_of_remaining_grids` | The finite-vector condition plus reflection and rigidity | The same exact target. |

Three proof obligations remain on this route.

1. Prove ordinary concavity of `oddCosRecip` on $(0,1)$, equivalently the remaining grid tests on an unbounded set of scales.
2. Prove [`MirrorInequality`](Spine/MirrorBound.lean) for each admissible set. For the even pullback of a zero-mean trace on a sector with $0<t≤1$, its weighted squared mass must be at most $2F(t)$ times the original sector energy. The full fraction is included. Empty sectors are handled in [EmptySector](Spine/EmptySector.lean).
3. Prove that attaining $r C(α)$ forces a rotation of the symmetric set up to null sets. The weaker concavity input for comparison leaves this equality analysis open.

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
| BX02–BX05 · scalar estimates | [Inventory](Spine/Inventory.lean), [Resolvent](Spine/Resolvent.lean), [Concavity](Spine/Concavity.lean) | Signature checks, scalar gap and curvature implications, and a strict tangent with positive intercept. The operator estimates are hypotheses. |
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

The latest [native build](https://github.com/randogelist/test/actions/runs/51891560202/job/160434023690)
finished with exit code 0 and no Lean warnings at [26d1b662](https://github.com/randogelist/attack-on-stokes/tree/26d1b6621dc4919d7c488fea8948651d3c0b1921/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/84fba71b73d61baff1534de33a356813776e5fa2/requests/steklov-last-e01-26d1b662-r1.json)
selected `+main:leanArts` on `leaner-e-01`. This revision contains 85 Lean
files, 6,277 lines, 326 public theorems, 41 private lemmas and 27 signature
checks. It adds 27 modules and 108 public theorems over the previous aggregate.
The final job rebuilt `Spine.MatrixCurvature`, `Spine.WideMidpoint`,
`Spine.LastTriple`, `Spine` and `main` and reused compatible dependencies.

| Earlier work check | Native result |
|---|---|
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
