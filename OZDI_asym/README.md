# OZDI_asym · Density and independence of shifted odd-zeta jets

The following six Lean 4.33.0 targets passed separate native work checks on `leaner-e-02` on 2026-12-19. Core and growth used [source `d32b4db2a5`](https://github.com/randogelist/attack-on-stokes/commit/d32b4db2a58ec504291d0f4a971e66629c16db1a). Density used [source `39a65fc95e`](https://github.com/randogelist/attack-on-stokes/blob/39a65fc95e4c8e789523421be5ec49aebe694d61/OZDI_asym/OZDI_asym/Density.lean).

| Target | Immutable request | Compiler result |
|---|---|---|
| `+OZDI_asym.main:leanArts` | [Core](https://github.com/randogelist/test/blob/02a0ee7f846dcad9494638288762fd9b62e08ede/requests/ozdi-asym-d32b4db2a5-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50429555849/job/155599406031) |
| `+OZDI_asym.Growth:leanArts` | [Growth](https://github.com/randogelist/test/blob/cd3e50c678f9dcbf0a1068ad6941813c6c1aba4a/requests/ozdi-asym-growth-d32b4db2a5-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50429940838/job/155600717531) |
| `+OZDI_asym.Density:leanArts` | [Density](https://github.com/randogelist/test/blob/7365978c76f2532b8246568c837f2c588a41356e/requests/ozdi-asym-density-39a65fc95e-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50432016941/job/155607662917) |
| `+OZDI_asym.DensityOne:leanArts` | [DensityOne, source `3e646b344a`](https://github.com/randogelist/test/blob/e998c32d75b0f64ad7e31857e432fc5683207991/requests/ozdi-density-one-3e646b344a-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50437463500/job/155625504895) |
| `+OZDI_asym.DensityOne.PrimeDetection:leanArts` | [Prime control, source `4c7f76cf55`](https://github.com/randogelist/test/blob/f9fd8216161d068962d6f8a0f9d7a758b0357054/requests/ozdi-density-one-prime-4c7f76cf55-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50436869084/job/155623572338) |
| `+OZDI_asym.DensityOne.SeparatedDensity:leanArts` | [Separated samples, source `95d9b8d2bd`](https://github.com/randogelist/test/blob/e3472587432ee3c7d4968423b163aa05353a45df/requests/ozdi-density-one-separated-95d9b8d2bd-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50437960155/job/155627165110) |

These checks cover the listed targets. An independent kernel audit and final certification remain outside their scope.

The core theorem is `Secondgen.Admission.OZDI_asym` in [main.lean](OZDI_asym/main.lean). Given a finite collection of polynomials with fixed complex coefficients in odd zeta values and derivatives, all its nonzero members satisfy

\[
 |P(Z(r))|>(r+1)^{-2r}
\]

for all sufficiently large shifts. Here \(Z(r)_{k,m}=\zeta^{(m)}(2(k+r)+3)\). A constant depending only on the family bounds the total number of exceptions in every interval. A polynomial may have any finite degree. There is no prescribed exponential growth of the test heights in this theorem.

The [growth theorem](OZDI_asym/Growth.lean) `Secondgen.Admission.OZDI_asym_growing` applies to any sequence of finite batches $S_0,S_1,\ldots$. It gives a nondecreasing schedule $d(r)\to\infty$ such that at every shift $r$, all nonzero tests in every batch $S_j$ with $j<d(r)$ satisfy the same strict inequality. The batches need not be nested. The theorem gives no prescribed rate for $d(r)$.

## Independence on every infinite set of shifts

In [Density.lean](OZDI_asym/Density.lean), `Secondgen.Admission.OZDIAsym.independent_on_infinite` proves that for every infinite $A\subseteq\mathbb N$, the sequences

$$
r\longmapsto\zeta^{(m)}(2r+2k+3),\qquad k,m\ge 0,
$$

are jointly algebraically independent over $\mathbb C$ modulo equality outside a finite subset of $A$. Each nonzero polynomial has only finitely many zero shifts. The theorem `uniform_failure_density` also proves that the supremum over all window starts of the exceptional fraction for any fixed finite family tends to zero as the window length grows.

The [DAI density note](../DAI/OZDI_SHIFTED_JET_DENSITY_B-TIER.txt) explains the quantifiers. [Uniform exceptions for bounded degree](../DAI/OZDI_UNIFORM_DENSITY_B-TIER.txt) is a further paper result.

## ZETA_FRONTIER · Differential algebraic independence over $\mathbb C(s)$

The [Lean theorem](OZDI_asym/ZETA_FRONTIER/main.lean) `Secondgen.Admission.ZETA_FRONTIER` states that the family

$$
\left( s\longmapsto \zeta^{(m)}(s+2k)\right)_{(k,m)\in\mathbb N^2}
$$

is algebraically independent over $\mathbb C(s)$. Every polynomial involves only finitely many shifts and orders. A relation would have to hold throughout some right half-plane. The theorem leaves open which relations hold at a single numerical argument.

The [coefficient comparison](OZDI_asym/ZETA_FRONTIER/Spine/Polynomial.lean) rewrites a polynomial with coefficients in $\mathbb C[s]$ as a polynomial in the extra variable $s$ with polynomials in the jets as coefficients. The [substitution](OZDI_asym/ZETA_FRONTIER/Spine/Ray.lean) $s=2r+3$ preserves nonzero polynomials and recovers the shifted jets. By the [leading-term theorem](OZDI_asym/FixedOrderZero/Leading.lean), each such nonzero test is nonzero for every sufficiently large $r$, ruling out an identity.

The [scalar extension](OZDI_asym/ZETA_FRONTIER/Spine/Scalars.lean) inverts each nonzero polynomial in $s$ because its finitely many roots lie outside some right half-plane. The lemma `rationalMap_X` identifies the indeterminate with the germ of $s\mapsto s$.

[Source `5c087aec26`](https://github.com/randogelist/attack-on-stokes/tree/5c087aec2690064ca0f3440f33bb93701b4c6e8b/OZDI_asym/OZDI_asym/ZETA_FRONTIER) · [Immutable request](https://github.com/randogelist/test/blob/c2dd4918f25ff2d99dd6b2f2f79ed91d0710a4df/requests/zeta-frontier-5c087aec26-e01.json) · [Native build exit 0](https://github.com/randogelist/test/actions/runs/50506197708/job/155840264353)

The Lean 4.33.0 work check on `leaner-e-01` reports only `propext`, `Classical.choice` and `Quot.sound` for both declarations. Independent final certification is separate.

## ZETA_FRONTIER_ODD_SPECIALISATION · Odd-zeta sequences over $\mathbb C(r)$

Let $A\subseteq\mathbb N$ be any infinite set of indices. Identify two sequences if they agree outside a finite subset of $A$. With $a_k(r)=\zeta(2(r+k)+3)$, the [Lean theorem](OZDI_asym/ZETA_FRONTIER_ODD_SPECIALISATION/main.lean) gives

$$
\operatorname{AlgInd}_{\mathbb C(r)} (a_k)_{k\ge0},\qquad
\operatorname{trdeg}_{\mathbb C(r)}\mathbb C(r)(a_k:k\ge0)=\aleph_0.
$$

Every fixed rational function $R\in\mathbb C(T)$ agrees with $\zeta(2r+3)$ at only finitely many natural indices where $R$ is defined. The [finite-coincidence proof](OZDI_asym/ZETA_FRONTIER_ODD_SPECIALISATION/Spine/Coincidences.lean) applies the order-zero theorem to $q(T)X-p(T)$ for $R=p/q$. The exceptional set can depend on $R$. These conclusions concern sequences and leave the arithmetic of each fixed value to a separate argument.

The [polynomial argument](OZDI_asym/ZETA_FRONTIER_ODD_SPECIALISATION/Spine/Polynomial.lean) uses eventual nonvanishing along the same odd ray as ZETA_FRONTIER. The [scalar extension](OZDI_asym/ZETA_FRONTIER_ODD_SPECIALISATION/Spine/Scalars.lean) sends $T$ to the index $r$ and proves joint independence for all shifted derivative orders before taking order zero. The [field construction](OZDI_asym/ZETA_FRONTIER_ODD_SPECIALISATION/Spine/Field.lean) proves that the subalgebra generated by the order-zero sequences is a domain before passing to its fraction field.

[Source `943fd2ffc7`](https://github.com/randogelist/attack-on-stokes/tree/943fd2ffc77d6ced273d237b45ccdd04ffe7c81d/OZDI_asym/OZDI_asym/ZETA_FRONTIER_ODD_SPECIALISATION) · [Immutable request](https://github.com/randogelist/test/blob/a61b7e679464842284133be3cefa8caa17fe8b2a/requests/zeta-frontier-odd-943fd2ffc7-e01.json) · [Native build exit 0](https://github.com/randogelist/test/actions/runs/50509002042/job/155848923199)

The Lean 4.33.0 work check on `leaner-e-01` reports only `propext`, `Classical.choice` and `Quot.sound` for all six printed declarations. Independent final certification is separate.

## ODD_ZETA_IRRATIONALITY_DENSITY · A height bound and its density consequence

For $j\ge 1$ let $x_j=\zeta(2j+3)-1$. Thus the first value is $\zeta(5)-1$.
Write $I(N)$ for the number of irrational $x_j$ with $1\le j\le N$.
The [centered-value identity](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Series.lean) identifies the real number used in Lean with the full complex difference. Subtracting one preserves irrationality. For a nonzero polynomial
$P\in\mathbb Z[X]$, write $H(P)=\max_i |[X^i]P|$ and let $E(P,N)$ count the
**rational** $x_j$ in this interval for which $P(x_j)\ne0$.

**Unconditional bounds.** If $P$ vanishes at a set $J$ of $h$ distinct sites, the [Lean statements](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/main.lean) give the first inequality below. The second holds for every $P\ne0$ and every $N$.

$$
H(P)>2^{h^2+4h-1},\qquad
N+2<I(N)+E(P,N)+\sqrt{\log_2 H(P)+5}.
$$

There is no degree bound and the indices can have gaps. The proof follows
[BX-02](../DAI/OZDI_KING_Local_Heights_B-TIER.txt).
After removing the initial power of $X$, the remaining constant term has magnitude at least one.
[Successive division](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Division.lean) by $X-x_j$
gives $H(P)\ge\prod_{j\in J}(1-x_j)/x_j$.
The [individual factors](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Factors.lean) satisfy

$$
\frac{1-x_j}{x_j}\ge 2^{2j+3}
\left(1-\frac{11}{40}\left(\frac49\right)^{j-1}\right).
$$

The losses sum to at most $99/200$. Hence the [finite product](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Product.lean)
retains more than half of $2^{h^2+4h}$, since the $i$-th positive index is at least $i$.
Take $J$ to be the covered rational sites, so
$h=N-I(N)-E(P,N)$, and complete the square.

**Conditional density transfer.** Suppose $P_N\ne0$ misses $E(P_N,N)=o(N)$
rational sites. If the normalized logarithmic heights are bounded above, then

$$
\liminf_{N\to\infty}\frac{I(N)}{N}
\ \ge\ 1-\sqrt{\limsup_{N\to\infty}\frac{\log_2 H(P_N)}{N^2}}.
$$

For example, an upper limit of $1/4$ would give a lower density at least $1/2$.
With $\log_2 H(P_N)=o(N^2)$ and the same coverage assumption, $I(N)/N\to1$.
The [count](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Counting.lean)
and [limit argument](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Limits.lean)
do not construct these polynomials from the height bound alone.

The public names below are in `Secondgen.Admission`.

| Lean theorem | Statement |
|---|---|
| `ODD_ZETA_HEIGHT_OBSTRUCTION` | Strict height bound at any finite set of positive indices |
| `ODD_ZETA_IRRATIONALITY_FINITE` | Finite inequality with the exact missed count |
| `ODD_ZETA_IRRATIONALITY_DENSITY` | Lower natural density with a finite normalized height limit superior |
| `ODD_ZETA_IRRATIONALITY_DENSITY_ONE` | Convergence to one with subquadratic logarithmic height |

[Source `47ca9c0a03`](https://github.com/randogelist/attack-on-stokes/tree/47ca9c0a03e25fa8018e85101451b134ac46af9e/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY) · [Immutable request](https://github.com/randogelist/test/blob/6d0cd50ea9ffc37d6a7dd0aea9581ad76986da95/requests/odd-zeta-irrat-density-47ca9c0a03-e01.json) · [Native build exit 0](https://github.com/randogelist/test/actions/runs/50511313423/job/155856117963)

The Lean 4.33.0 work check on `leaner-e-01` reports only `propext`, `Classical.choice` and `Quot.sound` for the centered-value identity and the four public theorems. Independent final certification is separate.

### Natural density of the uncentered values

The [count](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Actual.lean) used here is

$$
I(N)=\#\{1\le j\le N:\ \forall q\in\mathbb Q,\ \zeta(2j+3)\ne q\}.
$$

The [centering and converse proofs](OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Spine/Covers.lean)
identify this with the count for $x_j$ above and prove

$$
\frac{I(N)}{N}\to1
\quad\Longleftrightarrow\quad
\exists (P_N),\quad P_N\ne0,\quad E(P_N,N)=o(N),\quad \log_2 H(P_N)=o(N^2).
$$

For the forward implication take $P_N=1$. The missed count is exactly $N-I(N)$,
and the height is one. The reverse implication uses the height obstruction.
This explains why the cover criterion alone leaves a proof obligation.

**Using the external Hoffman theorem.** The [upstream declaration](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean)
gives algebraic independence of $\pi,\zeta(3),\zeta(5),\ldots$ over $\overline{\mathbb Q}$.
For each $j$, the coordinate indexed by `some j` is transcendental over $\mathbb Q$,
so it differs from every rational number. Hence $I(N)=N$ for every $N$ and the
ratio is one for every positive $N$. This argument uses the external result
directly and needs no estimate for polynomial covers.

| Lean declaration in `Secondgen.Admission` | Native Lean 4.33.0 result |
|---|---|
| `ODD_ZETA_IRRATIONALITY_DENSITY_ONE_IFF_COVERS` | Equivalence proved in both directions |
| `ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman` | Exact count from `PiOddIndependent` |
| `ODD_ZETA_IRRATIONALITY_DENSITY_ONE_of_hoffman` | Natural density one from the same hypothesis |

[Checked source](https://github.com/randogelist/attack-on-stokes/blob/c26bd461cd409eaaffa3db09269c699a4ce8e81b/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/main.lean) · [Request](https://github.com/randogelist/test/blob/9a16eb2570cfb46bc0c1caacd3971dc1dae8aaec/requests/odd-zeta-irrat-density-c26bd461cd-e01.json) · [E-01 build exit 0](https://github.com/randogelist/test/actions/runs/50512317172/job/155859185887)

The worker reported only `propext`, `Classical.choice` and `Quot.sound` for all nine
printed declarations. This check includes the conditional deduction. The
upstream independence theorem remains an explicit argument in the 4.33.0 build.

**Upstream application pending native verification.** The [standalone Lean source](Upstream434/OddZetaIrrationalityDensity.lean)
imports the [solution module](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/HoffmanBasis.json)
and states the exact count and limit without hypotheses. It targets
[Lean 4.34.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/lean-toolchain)
at Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Nine package names in the
[upstream dependency manifest](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/lake-manifest.json)
use Lean identifier escapes, including `«doc-gen4»`. The current
[worker controller](https://github.com/randogelist/test/blob/50c80ffc864da0ca3ded65ca4020c6a1aee58b41/ci/build_package.py#L111)
rejects these names. The 4.33.0 work check excludes this standalone file.
Independent final certification is separate.

## Density one for growing tests

The [paper proof](../DAI/OZDI_Density_One.md) gives a single set of shifts of density one. At each good shift $r$, all nonzero integer polynomials in the square of jets with labels and total degree at most $d_r=\lfloor\sqrt{\log\log r}\rfloor$ and height at most $\exp(r/\log r)$ pass a strict lower bound. The number of exceptions through $N$ is $O_\varepsilon(N^\varepsilon)$ for every $\varepsilon>0$.

The [unconditional Lean theorem](https://github.com/randogelist/attack-on-stokes/blob/3e646b344a9b9357acf03839dfbaa317d16d7cf0/OZDI_asym/OZDI_asym/DensityOne.lean#L189) is `Secondgen.Admission.OZDI_Density_One_unconditional`. The hypotheses of the [earlier reduction](https://github.com/randogelist/test/actions/runs/50435055852/job/155617624838) follow from an explicit dyadic cost estimate and prime interpolation with weighted Rolle steps. The [native work check](https://github.com/randogelist/test/actions/runs/50437463500/job/155625504895) passed. The worker's Lean dependency report lists only `propext`, `Classical.choice` and `Quot.sound`. For every positive δ, `OZDI_Density_One_one_sub_delta` gives more than $(1-δ)N$ good sites for every sufficiently large $N$. The [register](../DAI/OZDI_Density_One_B-TIER.txt) distinguishes this result from the separate conditional interval and height-free variants.

The optional [separated-sample proof](../DAI/OZDI_Density_One_Separated.md) proves the same statement via weighted Rolle steps on a grid closed under lowering the derivative order. [Its source at `95d9b8d2bd`](https://github.com/randogelist/attack-on-stokes/blob/95d9b8d2bd6bfe4ffc5a230b0e3abf5b3a36a154/OZDI_asym/OZDI_asym/DensityOne/SeparatedDensity.lean) passed a separate [native work check](https://github.com/randogelist/test/actions/runs/50437960155/job/155627165110) on `leaner-e-02` with exit code 0.

## Package layout

The archive adds a single sibling directory to [the pinned project tree](https://github.com/randogelist/attack-on-stokes/tree/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839). It relies on the existing local path packages in that source tree. It contains no compiler, external packages or compiled artifacts.

| Item | Selection |
|---|---|
| Package directory | `OZDI_asym` |
| Primary module target | `+OZDI_asym.main:leanArts` |
| Optional module target | `+OZDI_asym.Growth:leanArts` |
| Optional module target | `+OZDI_asym.Density:leanArts` |
| Optional module target | `+OZDI_asym.DensityOne:leanArts` |
| Optional module target | `+OZDI_asym.DensityOne.PrimeDetection:leanArts` |
| Optional module target | `+OZDI_asym.DensityOne.SeparatedDensity:leanArts` |
| Optional module target | `+OZDI_asym.ZETA_FRONTIER.main:leanArts` |
| Optional module target | `+OZDI_asym.ZETA_FRONTIER_ODD_SPECIALISATION.main:leanArts` |
| Optional module target | `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.main:leanArts` |
| Default library | `OZDIAsymCore` |
| Source baseline | `a4f8c9c8eb8955ba45bf17e37a307bed1b13e839` |

The default library excludes Growth, Density and DensityOne. The native core build resolved the local dependencies using the path manifest prepared from the project manifests for Secondgen and IrrationalityOperator.

## Source map

1. [Series.lean](OZDI_asym/Spine/Series.lean) identifies each polynomial with a Dirichlet convolution series, including the constant term.
2. [Prime.lean](OZDI_asym/Spine/Prime.lean) applies GP separation on the primes and the FDSP₂ prime-coefficient criterion to obtain a nonzero coefficient.
3. [Leading.lean](OZDI_asym/Spine/Leading.lean) takes the first surviving coefficient and proves a common numerical threshold.
4. [Windows.lean](OZDI_asym/Spine/Windows.lean) takes a finite intersection of tails and bounds the exceptional count.
5. [Growth.lean](OZDI_asym/Growth.lean) gives an optional nondecreasing schedule tending to infinity for any sequence of finite test batches. It gives no prescribed rate.
6. [Density.lean](OZDI_asym/Density.lean) proves the uniform limit, finite zero sets and algebraic independence modulo finite exceptions on any infinite set.
7. [DensityOne.lean](OZDI_asym/DensityOne.lean) and [its supporting modules](OZDI_asym/DensityOne) prove the growing-box theorem and give conditional uniform-window and height-free bounds.

The inputs do not include CX_BR, RH or P-admission. Algebraic independence of arithmetic functions under Dirichlet convolution occurs before evaluation. For numerical values at derivative order zero, see the [external theorem and deduction](../DAI/OZDI_LOGARITHMIC_DENSITY_HOFFMAN.md).

## Numerical independence at one fixed shift

**Scope.** The [external Hoffman theorem](../DAI/OZDI_LOGARITHMIC_DENSITY_HOFFMAN.md) establishes the order-zero statement mathematically with $b=0$. The discussion below concerns the independent route from the project’s sequence criteria. Put $x_r(k)=\zeta(2(r+k)+3)$ for $k\ge0$. The proposition `Secondgen.Admission.OZDI_ONE_FIXED_SHIFT` asks whether
$$
 \exists b\in\mathbb N,\qquad
 \operatorname{AlgInd}_{\mathbb Q}\{x_b(k):k\in\mathbb N\}.
$$
Every finite tuple of distinct coordinates must pass every nonzero rational polynomial at this same $b$. Setting $b=0$ would start the family at $\zeta(3)$. A witness $b>0$ would give only a tail.

For a nonzero polynomial $p\in\mathbb Q[X_0,X_1,\ldots]$ using finitely many variables, write $E_p=\{r:p(x_r)=0\}$. The theorem for sequences gives finiteness of $E_p$ for each $p$ separately. The following criterion identifies exactly the missing uniform estimate for a particular $b$.

$$
 \operatorname{AlgInd}_{\mathbb Q}(x_b)
 \iff \forall p\ne 0,\quad |E_p|\le b.
$$

Independence at $b$ passes to every later shift because later families are subfamilies. Conversely, if $p(x_b)=0$ for some nonzero $p$, the polynomial
$$
 Q=\prod_{j=0}^{b}p(X_j,X_{j+1},\dots)
$$
is nonzero and vanishes at all $b+1$ shifts $0,\ldots,b$. The factor $j=b-r$ witnesses the zero at shift $r$.

Consequently the numerical good shifts form either the empty set or a full tail. If the first good shift is $b>0$, dependence at $b-1$ gives a polynomial with exactly $b$ zeros. If no shift is good, each finite prefix has a single nonzero witness polynomial, even though no fixed witness can vanish infinitely often.

A second criterion tests recurrence of exact zeros. Independence at $b$ is equivalent to requiring that every nonzero polynomial vanishing at $b$ vanish again at some $s>b$. Indeed, given any relation at $b$, take its last zero $L$ and translate all variable indices by $L-b$. This creates a relation whose last zero is exactly $b$.

### An equivalent test using rational partial sums

For the **same fixed $b$** at every stage, form
$$
 S_{b,n}(k)=\sum_{m=1}^{2^n}m^{-2(b+k)-3}.
$$
The finite-sum criterion is
$$
 \forall p\in\mathbb Q[X_0,X_1,\ldots]\setminus\{0\},\
 \exists n_p,\ \forall n\ge n_p,\qquad
 2^n |p(S_{b,n})|>1.
$$
The expression $p(S_{b,n})$ involves only rational numbers. The proof uses the tail estimate
$$
 2^n |S_{b,n}(k)-x_b(k)|
 \le\sum_{m>2^n}m^{-2}\longrightarrow0.
$$
Each term satisfies the inequality since $m>2^n$ and $2(b+k)+3\ge3$. The scaled error also tends to zero after evaluation by any fixed polynomial, by the product rule for differences. Thus if $p(x_b)=0$ the scaled magnitude tends to zero. If $p(x_b)\ne0$ it tends to infinity. A check at one finite stage does not prove the eventual bound.

### The scalar growth form

Choose a surjective enumeration $(p_j)$ of all nonzero rational polynomials in the countable family. Define
$$
 G_b(n)=\max\!\left(\{1\}\cup
 \left\{\frac{1}{\max(2^{-\lfloor n/(j+1)\rfloor},\,|p_j(S_{b,n})|)}:0\le j<n\right\}\right).
$$
Independence at $b$ is equivalent to $G_b(n)=\exp(o(n))$. A fixed relation reaches its exponentially growing cap eventually. In the absence of relations every fixed entry is eventually bounded, and the caps bound the exponential rates of entries with large $j$. The Lean enumeration is noncomputable. The truncation length $2^n$ is explicit and independent of the zeta values.

**Evidence boundary.** The equivalences hold unconditionally. Exhibiting even one $b$ for which a criterion holds remains open here. In particular, per-polynomial finiteness alone supplies no common bound.

### Why the sequence theorem alone cannot settle the target

Consider $u_r=2^{-r!}$, which is rational at every index. Substitution of $u_r,\ldots,u_{r+d}$ in a nonzero polynomial with coefficients in $\mathbb C[T]$ gives a finite sum
$$
 \sum_\alpha c_\alpha(r)\,2^{-r! f_\alpha(r)},\qquad
 f_\alpha(r)=\sum_{k=0}^d\alpha_k\prod_{j=1}^k(r+j).
$$
The products are monic polynomials of distinct degrees, so different multi-indices yield different $f_\alpha$. After some index their order is fixed. The smallest exponent among the terms with nonzero coefficient polynomial is unique. The other exponents exceed it by at least $r!$ in the power of 2. That decay outweighs any polynomial ratio of coefficients, so the sum is eventually nonzero.

Thus even the finite-zero property for polynomial coefficients in $r$ can hold for an entirely rational sequence. The obstruction is to inferring numerical independence from those quantifiers alone. This example makes no claim about the arithmetic of $\zeta$.

The `+OZDI_asym.FixedOrderZero:leanArts` work check passed on `leaner-e-01` with Lean 4.33.0. The dependency reports for the criteria list only `propext`, `Classical.choice` and `Quot.sound`. The existence statement in that module is a proposition definition. These results do not constitute independent final certification.

[Lean definitions and theorems](https://github.com/randogelist/attack-on-stokes/blob/cbaac7b86c21a2a12614c5df6b3e1b8cc78b33c4/OZDI_asym/OZDI_asym/FixedOrderZero.lean#L29) · [Immutable request](https://github.com/randogelist/test/blob/8754b285aa4e4e51c116440d9cb2636bee246002/requests/ozdi-fixed-order-zero-cbaac7b86c-e01.json) · [Native build exit 0](https://github.com/randogelist/test/actions/runs/50439294928/job/155631498032)

## Fixed derivative order zero

For $a_r=\zeta(2r+3)$, every $d\ge 0$ and every fixed nonzero $P\in\mathbb C[T,X_0,\dots,X_d]$, the set
$$
 \{r\in\mathbb N : P(r,a_r,\ldots,a_{r+d})=0\}
$$
is finite. The cutoff can depend on $P$. There is no degree or height restriction on the fixed test.

In Lean, the coefficients have type `Polynomial ℂ` and $T$ is evaluated at the natural index $r$ cast to $\mathbb C$. The root theorems are `Secondgen.Admission.OZDI_FIXED_ORDER_ZERO` and `Secondgen.Admission.OZDI_FIXED_ORDER_ZERO_finite`.

The proof writes $P=\sum_j T^j P_j$. For each nonzero $P_j$ the existing leading-term theorem gives $P_j(a_r,\ldots,a_{r+d})\sim c_j n_j^{-2r}$ with $c_j\ne0$ and $n_j\ge1$. Select the smallest $n_j$ and, among ties, the largest $j$. After division by $r^j n_j^{-2r}$ the selected term tends to $c_j$ and every other term tends to zero. A left inverse for the polynomial substitution ensures that a nonzero test stays nonzero when embedded into the jet variables.

Clearing a common denominator gives the mathematical corollary that the shifted sequences are algebraically independent over $\mathbb C(T)$ modulo eventual equality. The Lean statements above use polynomial coefficients directly. A relation at one particular numerical shift is still possible.

The optional target `+OZDI_asym.FixedOrderZero:leanArts` passed on `leaner-e-01` with Lean 4.33.0. Both declarations report only `propext`, `Classical.choice` and `Quot.sound`. This is a native work check. Independent certification is separate.

[Checked source](https://github.com/randogelist/attack-on-stokes/blob/8a865270336a86d2545ef284ace3722d01bce858/OZDI_asym/OZDI_asym/FixedOrderZero.lean#L22) · [Immutable request](https://github.com/randogelist/test/blob/fe617a14581225a93f57b1d44458f1f14bfe74d0/requests/ozdi-fixed-order-zero-8a86527033-e01.json) · [Build exit 0](https://github.com/randogelist/test/actions/runs/50438405107/job/155628566825)

## Fixed argument, growing derivative order

[FixedOdd.lean](OZDI_asym/FixedOdd.lean) fixes the argument at $3$ and considers the pair of derivative orders $n,n+1$. The Lean 4.33.0 target `+OZDI_asym.FixedOdd:leanArts` passed on `leaner-e-01` on 19 December 2026.

- [Checked source](https://github.com/randogelist/attack-on-stokes/blob/4d812530c5c4779b1801365134097b13283efbdc/OZDI_asym/OZDI_asym/FixedOdd.lean) · [Request](https://github.com/randogelist/test/blob/377c8e4397fe2478fe035a05bf1c252ce975c519/requests/ozdi-fixed-odd-4d812530c5-e01.json) · [Build exit 0](https://github.com/randogelist/test/actions/runs/50437360023/job/155625178928)
- [Paper proof](../DAI/OZDI_FIXED_ODD_DERIVATIVE_DENSITY.md) · [B-Tier register](../DAI/OZDI_FIXED_ODD_DERIVATIVE_DENSITY_B-TIER.txt)

`Secondgen.Admission.OZDI_FIXED_ODD_DERIVATIVE_DENSITY` gives a common tail starting at $n=20$ for nonconstant integer polynomials of total degree at most $n-\lceil 2n/\log n\rceil$ and height at most $n/4$. The absolute margin is $2n!/(5\cdot 2^{n+1})$. At most 19 positive orders fail in any window, and the supremum of the failure proportion tends to zero.

[FixedOddSharp.lean](https://github.com/randogelist/attack-on-stokes/blob/09dd0ae70ceaf7d5e6f1ac29df4fd913ffbb3b78/OZDI_asym/OZDI_asym/FixedOddSharp.lean) raises the height to $n/2-1$ at the same margin and cutoff. For each odd $n\ge21$, $Y+((n+1)/2)X$ fails the margin. The theorem `Secondgen.Admission.OZDI_FIXED_ODD_DERIVATIVE_DENSITY_SHARP` gives $1/2$ as the least upper bound of all eventually valid linear coefficients. Membership at $1/2$ remains open.

The optional target `+OZDI_asym.FixedOddSharp:leanArts` passed on `leaner-e-01`. [Request](https://github.com/randogelist/test/blob/9c5d137bdaeb1c5eb98534d72c70a9c7fd827cea/requests/ozdi-fixed-odd-sharp-09dd0ae70c-e01.json) · [Build exit 0](https://github.com/randogelist/test/actions/runs/50438731787/job/155629658739)

## Lower logarithmic density of numerical transcendence

**CORRECTION:** The [Hoffman deduction and determinant calculation](../DAI/OZDI_LOGARITHMIC_DENSITY_HOFFMAN.md) give the requested bound with $\rho=1$ using published algebraic independence. The [shared deduction](OZDI_asym/LogarithmicDensity/Hoffman.lean) [passed E-01](https://github.com/randogelist/test/actions/runs/50449091750/job/155662967718) with that theorem as a parameter. The [no-hypothesis entry point](Upstream434/LogarithmicDensity.lean) imports the actual proof on the upstream Lean 4.34.1 pin and awaits an end-to-end build.

### Independent KING route

The optional [LogarithmicDensity.lean](OZDI_asym/LogarithmicDensity.lean) target
`+OZDI_asym.LogarithmicDensity:leanArts` uses the same numerical sites as
[Windows.lean](OZDI_asym/NumericalDensity/Windows.lean). Write
$T=\{j\ge 1:\zeta(2j+3)\text{ is transcendental over }\mathbb Q\}$ and
$g(n)=\max(1-J(n)/(n\log n),0)$ for $n\ge 3$, with $g(1)=g(2)=0$.

Under the eventual prefix estimate `ProjectionBound J`, the theorem
`Secondgen.Admission.OZDI_LOGARITHMIC_DENSITY` gives

$$
\liminf_{N\to\infty}\frac{1}{\log N}\sum_{3\le n\le N}\frac{g(n)}n
\le \liminf_{N\to\infty}\frac{1}{\log N}\sum_{j\in T,\ j\le N}\frac1j.
$$

The corollary `OZDI_LOGARITHMIC_DENSITY_half` gives a lower bound of $\rho/2$
on the right if $\{n\ge3:J(n)\le n\log n/2\}$ has lower logarithmic density
at least $\rho$. Neither mean needs to converge.
The variant `OZDI_LOGARITHMIC_DENSITY_half_local` needs the projection
estimate only at the scales meeting the half threshold.
`OZDI_LOGARITHMIC_DENSITY_local_heights` applies the same restriction
to both height estimates below.

[Projection.lean](OZDI_asym/LogarithmicDensity/Projection.lean) makes both
arithmetic inequalities explicit. The first bounds the algebraic fraction by
$D_n(H_n+\sqrt n)/(n\log n)+(4\log\log n+2\log 8+3)/\log n$.
The second is $D_n(H_n+\sqrt n)\le J(n)$ from the
[KING projection argument, equation (2)](../DAI/OZDI_KING_PROJECTION_BOUND.md).
The theorem `OZDI_LOGARITHMIC_DENSITY_of_heights` takes these estimates as
hypotheses on supplied sequences. Constructing the arithmetic data and
proving positive lower logarithmic density of the saving scales remain
outside the formal transfer.

### How the transfer works

Write $A(n)=\#(T\cap[1,n])$. The induction in
[Abel.lean](OZDI_asym/LogarithmicDensity/Abel.lean) bounds the sum of
prefix averages. Its boundary term also handles an empty prefix.

$$
\sum_{n=1}^N\frac{A(n)}{n^2}+\frac{A(N)+1}{N+1}
\le 1+\sum_{j\in T,\ j\le N}\frac1j.
$$

At step $n$ the right side minus the left side increases by
$(n-A(n))/(n^2(n+1))\ge0$. On a selected scale the height inequalities give
$1/2\le A(n)/n+o(1)$. On every other scale the indicator of the selected set is zero.
This step is `OZDI_LOGARITHMIC_DENSITY_on_scales`, which takes an
arbitrary predicate on the scale index.
[Transfer.lean](OZDI_asym/LogarithmicDensity/Transfer.lean) sums the
inequality with weights $1/n$. Removing any finite initial segment changes
the numerator by a bounded amount. The zero denominators at $N=0,1$ in
Lean's real division do not affect a lower limit at infinity. The bound
$\sum_{n=1}^N 1/n\le1+\log N$ controls the remaining error after division
by $\log N$. This proves the factor $1/2$ with a lower limit on each side.

The projection estimate alone does not force any saving. For instance, as
a test of the numerical hypothesis, $J(n)=n\log n$ satisfies
`ProjectionBound` since the right side is at least one for all large $n$.
Here $g(n)=0$ and the half-saving set is empty. This example only concerns
the numerical inequality. It makes no claim that these costs arise from
KING relations.

### An exact coefficient test

For the paper specialization $J(n)=\log\|\operatorname{coeff}G_n\|_2$,
write $B_n=\sum_\alpha a_{n,\alpha}^2$ for a nonzero integer polynomial
$G_n$ with coefficients $a_{n,\alpha}$. Then $B_n\ge1$. At each $n\ge3$,

$$
J(n)\le\frac{n\log n}{2}
\quad\Longleftrightarrow\quad
\log B_n\le \log(n^n)
\quad\Longleftrightarrow\quad
B_n\le n^n.
$$

This calculation uses $2J(n)=\log B_n$ and strict monotonicity of the
logarithm. It is a paper interpretation of the threshold. The Lean
statements take $J$ as a real sequence. To use the test one still needs
valid relations, the numerical bounds above and a lower logarithmic
density estimate for the passing scales.

### Native work check for the original transfer

On 19 December 2026, `leaner-e-01` finished the requested Lean 4.33.0 build with exit code 0. The seven public statements printed only `propext`, `Classical.choice` and `Quot.sound`. The arithmetic inequalities and frequency assumption remain theorem parameters. This check covers the conditional transfer.

[Checked source](https://github.com/randogelist/attack-on-stokes/blob/c144a543ac40e01428a1cd851be206977f053bf5/OZDI_asym/OZDI_asym/LogarithmicDensity.lean) · [Request](https://github.com/randogelist/test/blob/9d52d497c8a6e07cc988f01f39275517923c57de/requests/ozdi-logarithmic-density-c144a543ac-e01.json) · [Build exit 0](https://github.com/randogelist/test/actions/runs/50448427416/job/155660847534)
