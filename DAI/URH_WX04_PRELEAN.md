# WX-04 / WX-I04 · Grand readouts from finite prime powers

DAI · [Revision 4 readout and reflection contracts](https://github.com/randogelist/attack-on-stokes/tree/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05) · [Revision 5 reflection inputs](https://github.com/randogelist/attack-on-stokes/blob/6e0f87d96d5f6ff36fbdad0942490c03128d2d21/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4853-L4865)

**[WX-04 / H-04](URH_WX_TASKS/WX-04_Grand_Readouts.txt) remains open for the selected family.** The [original conditional construction](#prepared-prelean-source) has a worker receipt. Worker 1 checked the [Euler estimates](#prelean-estimates-from-the-local-euler-identity) at [`b488944bc3`](URH_WX_NATIVE.md). The [multiplicity count](#prelean-counts-from-compact-convergence) passed the [joint check](URH_WX_NATIVE.md) at `46b0812e33`. The paper argument below derives all six fields for standard completed unitary cuspidal $L$-functions over number fields using the classical analytic results in [§2](#2-the-standard-automorphic-case). [§6](#6-return-to-the-selected-family) states the transfer to the selected objects and shows why the family signature alone cannot give it.

The arithmetic statistic uses the roots of a **finite polynomial** built at $s=3$. The input consists of prime powers up to $X$ and finitely many derivatives of the completion factor. The roots of the continued $L$-function occur only in the proof. A shrinking window recovers precisely the critical trace, even if zeros elsewhere approach the axis at large heights. A separate calculation gives the full logarithmic derivative. No sparse upper estimate enters either calculation.

The [product construction](#prelean-from-a-completed-euler-product) starts in the original $s$ coordinate and gives both readings from the same arithmetic data. The [principal example](#prelean-for-the-principal-zeta-object) specializes it to Riemann's $\xi$ and separates the comparison with the principal moment statistic. The [character construction](#prelean-for-characters-and-their-products) treats every conductor, imaginary translates and finite products with multiplicities. [Worker 2](URH_WX_NATIVE.md) checked these extensions via `URHWXExtensionCheck` at `32785d4522`.

## Prepared PreLean source

The entry point is [`URHWXGrand.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrand.lean) in `Secondgen.Admission.OddURH.GrandReadout`. The opt-in target is `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrand:leanArts`. [Worker 1](https://github.com/randogelist/test/actions/runs/50553581567/job/155987950872) built all six modules at `fc9bee4781` with exit code 0. Of the [16 axiom reports](URH_WX_NATIVE.md), nine list only the three standard axioms and seven also use `RHAX00_FAMILY_DATA`.

| Declaration | What the source supplies | What the caller supplies |
|---|---|---|
| `selected_reflection_of_sides` | WX-I04 on each selected object | Its functional equation, left marks giving zeros and right zeros giving marks. The full correspondence also works via `selected_reflection`. |
| `selected_model_h4` | H-04 using the constructed statistic | A completion and Euler data for each object, plus the three approximation inputs below |
| `selected_h4` | H-04 using the selected statistic | The same inputs and `TestMatch`, pointwise in the object, anchor and support radius |
| `selected_budget_iff` | The [WX-06 mean comparison](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Grand.lean) for exactly `bG`, `fG D`, `aG` | The inputs to `selected_h4` |
| `selected_root` | The application of `selected_b_tier_root` with that H-04 argument | The inputs to `selected_h4` and H-01, H-02, H-03, H-05, H-06, H-07 |

[`Completion`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandDivisor.lean) fixes an entire function, its normalization, a functional equation, a right strip bound and exact marks. The divisor uses the analytic order at each distinct zero. [`EulerData`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandRoots.lean) specifies the factor near 3 and the coefficients supported on prime powers. The polynomial depends only on these data. Three inputs connect it to the completion.

1. [`RootWindow`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandRoots.lean) gives finite multisets at each fixed radius as in §4. Each zero gets as many roots as its analytic order, eventually within distance $1/d$. The remaining roots have modulus at least $N+3$.
2. [`AnchorLimits`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPolynomial.lean) gives convergence of the polynomial and its first derivative at both signs of every anchor.
3. [`SmallTail`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPolynomial.lean) bounds the sum of inverse squared moduli of the remaining roots by any prescribed positive tolerance for all large radii and then all large cutoffs.

The source derives the compact-test limits, the [reflection of orders](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandReflection.lean), the finite logarithmic derivative identity and the full expansion. The [series argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandSeries.lean) then gives summability, integrability and the gap with the ordered limits. It also includes the oscillating statistic from §6 as a check on the need for convergence.

## PreLean estimates from the local Euler identity

The separate entry point [`URHWXGrandEstimates.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandEstimates.lean) prepares the three inputs above. Its target is `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandEstimates:leanArts`. Worker 1 checked this extension at `b488944bc3`. The receipt for `fc9bee4781` covers the earlier six modules only.

For each fixed completion and its Euler data, this intermediate target takes three hypotheses. [The next target](#prelean-counts-from-compact-convergence) constructs the third from the first.

| Input | Required information |
|---|---|
| [`LocalEuler`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandEuler.lean) | The weighted coefficient sum in §1 is finite. On one disk about $w=0$, the finite logarithms converge pointwise to a value whose exponential times $G(3+w)/G(3)$ equals $H(c+w)$. |
| [`Completion.Growth`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandTaylor.lean) | For $2\le q<4$, the modulus of $H(c+w)$ on $\lvert w\rvert=4(2^n+c)$ is at most $\exp(Cq^n)$. The bound in §1 gives this with $q=2^\theta$ after increasing $C$. |
| [`Clusters`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandClusters.lean) | At each fixed radius, a finite multiset partition labels one convergent polynomial root per occurrence of a completion zero. The sites cover the required heights and the remaining roots have modulus at least $N+3$. No convergence rate is assumed. |

**How the estimates fit together.** The Euler tail is bounded by a constant times $X^{-1/4}$ on a smaller disk. The [coefficient estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandGerm.lean) gives a polynomial error relative to the Taylor truncation of at most $C(d+1)2^{-d}$ throughout $|z-c|\le 2(d+c)$. On a fixed disk the Taylor tail is at most $B2^{-d}$. These two estimates give compact convergence and hence `AnchorLimits` for both signs of every anchor.

At a root approaching a zero of order $m$, the error times $d^m$ tends to zero. Local analytic factorization then yields the distance bound $1/d$ required by `RootWindow`. This argument works with any labeling satisfying `Clusters`.

For `SmallTail`, the [maximum modulus argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandGrowth.lean) counts polynomial roots in disks of radius $2^n$, with a degree bound once $2^n>d$. For a count at most $Kq^n$, the [sum over shells](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandTail.lean) bounds the inverse-square sum of any submultiset beyond $2^m$ by $Kq(q/4)^m/(1-q/4)$. The threshold can therefore be fixed before choosing the support radius and the prime cutoff.

`selected_model_h4_of_euler` uses the constructed statistic. `selected_h4_of_euler` also requires `TestMatch`. The latter passes the same readings to `selected_euler_budget_iff` and `selected_root_of_euler`. The selected realization, the test match and the independent WX-06 estimate remain open. The optional single-limit refinement in §4 remains on paper.

## PreLean counts from compact convergence

The entry point [`URHWXGrandCounts.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandCounts.lean) is prepared for `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCounts:leanArts`. [Worker 1](URH_WX_NATIVE.md) checked this module via `URHWXPreleanCheck` at `46b0812e33`. For each `Completion` and `EulerData`, `LocalEuler.compact_limits` uses only `LocalEuler`. The full reading in `LocalEuler.readings_of_growth` also uses `Completion.Growth`.

**Local count.** Write $H(w)=(w-z)^m g(w)$ on a fixed closed disk with $g$ holomorphic and nonzero there. Let $P_X$ converge uniformly to $H$ on this disk. If $m>0$, then eventually $|P_X(z)|$ is smaller than every boundary value of $|P_X|$. The [maximum principle applied to the reciprocal](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandDisk.lean) forces a root $a_X$ inside. Every such choice tends to $z$ because every closed annulus away from $z$ is eventually free of roots.

Set $F(w)=(w-z)^{m-1}g(w)$ and divide out one factor, $P_X(w)=(w-a_X)Q_X(w)$. On the circle of radius $r$ the denominator has modulus at least $r/2$ eventually. The identity

$$
(w-a_X)(F(w)-Q_X(w))=H(w)-P_X(w)+(z-a_X)F(w)
$$

gives uniform convergence there. The [maximum principle for the difference](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandDivision.lean) extends convergence to the disk. [Induction on $m$](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandMultiplicity.lean) now counts one singleton at each step, even when the quotient vanishes at the same root. At $m=0$ the nonzero limit has a positive minimum modulus on the disk, so the count stops.

**One partition for each $N$.** Take all [sites](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandSites.lean) in $|z|\le N+3$, including boundary zeros. The strip bound and reflection place every zero with $|\Im z|<N+1$ inside. Choose each local radius so its doubled disk contains no other zero. The smaller closed disks are pairwise disjoint. Removing their interiors from the outer disk leaves a compact set on which $H$ never vanishes. Eventually no polynomial root lies there. [Counting each occurrence](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPartition.lean) gives `Approximation.clusters_exist`, with every unassigned root outside the outer disk. The cutoff may depend on $N$.

**Growth for the full reading.** `Completion.growth_of_order` converts the pointwise form of the §1 bound into the required dyadic estimate. On the chosen circles $1+|w|=11+4\cdot 2^n\le 15\cdot 2^n$, so the new constant is $15^\theta C$ and $q=2^\theta<4$.

`selected_model_h4_of_growth` uses the constructed statistic. `selected_h4_of_growth` adds `TestMatch` for the selected statistic. Neither takes a root-count hypothesis. `selected_growth_budget_iff` passes these readings to WX-06 and `selected_root_of_growth` still takes H-01, H-02, H-03, H-05, H-06 and H-07.

## PreLean from a completed Euler product

The opt-in entry point [`URHWXGrandArithmetic.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandArithmetic.lean) has target `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandArithmetic:leanArts`. Each object starts with a [`Completed` product](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandCompleted.lean). Supply the entire pole-cleared $\Lambda$, its same-object functional equation, the exact marks and an independent factor $G$ nonzero on $\Re s>1$. On that half-plane supply $\Lambda=GL$ with the [WX-03 Euler logarithm](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Trace.lean) for $L$ and coefficients supported on prime powers. This sufficient condition uses the whole right half-plane. The earlier local route remains available under §1.

Dividing by the nonvanishing exponential gives regularity of $G$. The product gives $\Lambda(3)\ne0$ and the right strip bound. If $\Lambda(1-\bar s)=\varepsilon\overline{\Lambda(s)}$, the centered function has phase $\varepsilon\overline{\Lambda(3)}/\Lambda(3)$. [Subtracting the series at 3](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandLogSeries.lean) gives the exact block in §1. Absolute convergence at $5/2$ supplies its weight, so `Completed.localEuler` has no polynomial or limit input beyond the Euler expansion.

The [order bound](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandOrder.lean) on $\Lambda$ uses $\exp(C(1+|s|)^\theta)$ with $1\le\theta<2$. Translation and normalization preserve the exponent. The [finite slope](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandSlope.lean) is the real part of $G'/G$ at $\sigma_j$ minus the real part of the logarithmically weighted sum in §1 through $X$. Its limit `Completed.slope` equals the full reading. The derivative of the factor remains in both formulas.

**Comparing statistics.** Write $P$ for the selected statistic and $Q$ for the constructed one. [`OrderedMatch P Q`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandStatistic.lean) asks for each $j$ that

$$
\lim_{X\to\infty}\bigl(P(X,u_{j,N})-Q(X,u_{j,N})\bigr)=d_j(N)
\quad\text{for every }N,\qquad
\lim_{N\to\infty}d_j(N)=0.
$$

Adding or subtracting the known inner limits of $Q$ shows that this is equivalent to convergence of $P$ in the same order to the critical reading. `TestMatch` is the case $d_j(N)=0$ for every $N$. The example `corrected` adds $u(0)$ when $u(1)=0$. This changes the radius-zero test and leaves all radii $N\ge1$ unchanged. It separates the two conditions for the unrestricted statistic type. `Completed.ordered_gap` uses a common prime cutoff for the finite slope and $P$, then takes the support limit to obtain the off-axis integral.

| Declaration | Selected-family inputs |
|---|---|
| `selected_model_h4_of_products` | A `Completed` product for the exact marks of each $g$ and its `OrderBound`. Uses $Q$. |
| `selected_h4_of_products` | The same data and `SelectedMatch`, the ordered comparison at every $g$. Uses $P$. |
| `selected_product_budget_iff` | The same inputs as `selected_h4_of_products`. WX-06 still has to establish the estimate. |
| `selected_root_of_products` | The selected readout inputs and H-01, H-02, H-03, H-05, H-06 and H-07. |

## PreLean for the principal zeta object

The [zeta product](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandZeta.lean) uses the modulus-one character, $\ell_{p^k}=1/k$, and $G(s)=s(s-1)\Gamma_{\mathbb R}(s)/2$. This gives the entire $\xi$ with the same normalized $H$ as in §6. The [zero correspondence](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/hvr-resolvent-4330-v1/project/src/RiemannHypothesis/Xi/RiemannHypothesisBridge.lean) excludes the trivial zeros and the totalized pole. The joint check included both targets below.

* [`URHWXGrandXi.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandXi.lean) prepares `Xi.readout` for `IsMathlibNontrivialZetaZero`. In the [theta estimate](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/hvr-resolvent-4330-v1/project/src/RiemannHypothesis/Xi/EntireXiMellinGrowth.lean), the change of variables $z=i/2-is$ puts the Jensen center at distance $|s|$. The maximum principle extends the boundary bound to its disk. A fixed index shift $m=n+k$ covers every required WX-04 circle, and $(m+2)2^m\le 2\cdot3^m$ gives $q=3$. This construction uses the finite polynomial statistic.
* [`URHWXGrandPrincipal.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrincipal.lean) compares this statistic with [the principal moments](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrincipalSpine.lean). It uses the existing `principal_limit` and `principal_response_limit` to identify the ordered moment reading with the **full** $\xi$ slope. `Xi.moment_match_iff` then gives an equivalence with RH. Indeed, equality with the critical reading makes every gap zero, so the sparse criterion gives RH. Conversely, under RH the supported kernel vanishes almost everywhere. Neither the comparison nor RH is asserted here.

`Xi.at_index` requires a two-way identification of a given index's marks. No index is inferred from this example. The family-wide product assignment, its growth bounds and the comparison for the selected statistics remain open.

## PreLean for characters and their products

[`URHWXGrandCharacters.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandCharacters.lean) prepares `Primitive.readout d t` for every primitive Dirichlet character $d$ and real shift $t$. The marks are exactly [`WX01.twistedPrimitiveMarks`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeTwist.lean) at $(d,t)$. The arithmetic input comes from [the shifted Euler logarithm](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeEulerTwist.lean). Writing $u=s+it$ and $N$ for the conductor, the [primitive object](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrimitive.lean) has

$$
\ell_{p^m}=\frac{(\chi(p)p^{-it})^m}{m},\qquad
\Lambda_t(s)=
\begin{cases}
  \xi(u) & N=1,\\
  N^{u/2}\Gamma_{\mathbb R}(u+a)L(u,\chi) & N>1,\quad \Re u>1,
\end{cases}
$$

where $m\ge1$ and $a$ is the parity. The second formula continues by the completed function, including at the gamma poles. The conductor and the shift belong in the factor as well as in the completion.

Since $1-\bar s+it=1-\bar u$, the [functional equation and inverse-character conjugation](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/AHVRCharacterReflection.lean) give reflection on this same translate. Applying the unshifted identity twice at $2$ and cancelling the nonzero value there gives $|\varepsilon|=1$. For a nonprincipal character a completion zero with $\Re u\ge1$ would give an $L$-function zero there. For $\xi$ the strip follows from the principal argument above. Reflection excludes $\Re u\le0$. These steps leave both open half-strips available to the divisor.

`characterReadout T` uses the strip zeros of the actual character presented at any positive level. WX-01 identifies those zeros with its primitive conductor marks. The two readings both use the conductor completion. The omitted factors can have boundary zeros and are excluded from this divisor.

**Growth before centering.** The [disk estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandEnvelope.lean) is $|\Lambda(s)|\le\exp(C3^n)$ for $|s|\le2^n$. The constant may depend on the character, list and shift. The argument has three steps.

1. For each residue $r$, the even theta kernel has constant term $\mathbf{1}_{r=0}$ at infinity and its cosine dual has constant term $1$. Both odd constant terms vanish. [Subtract the constants](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandHurwitz.lean) and extend each exponential tail estimate to $x>1$ by compactness, treating the modified value at $1$ separately.
2. [Inversion uses the dual kernel](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandKernel.lean). Take the smaller decay rate and larger amplitude. The bounds above and below $1$ become $A e^{-px}$ and $A x^{-k}e^{-p/x}$ with $k=1/2$ or $3/2$. For a Mellin argument of modulus at most $2^n$, the integer $2^n+1$ suffices for both powers in the [factorial estimate](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/hvr-resolvent-4330-v1/project/src/RiemannHypothesis/ComplexAnalysis/FactorialDyadicGrowth.lean). Its logarithmic bound is $O((n+1)2^n)$, dominated by $O(3^n)$. The substitutions $s/2$ and $(s+1)/2$ cost at most one dyadic step.
3. For $\chi\ne1$, the [two polar corrections](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandConductor.lean) vanish by $\chi(0)=0$ and $\sum_{j\bmod N}\chi(j)=0$. The finite residue sums, conductor powers, products and fixed translates preserve the disk bound. At conductor one use the $\xi$ disk estimate. Taking $2^n\le1+|s|<2^{n+1}$ now gives `OrderBound` with $\theta=\log_2 3<2$.

**Products and repeated zeros.** A [`CharacterPresentation Z`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPresentation.lean) fixes one finite list of twists and identifies $Z$ in both directions with the union of their conductor marks. The conductor reduction removes imprimitive Euler factors on the open strip. The [centered product](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandProducts.lean) retains every occurrence. If two factors have orders $2$ and $1$ at the same centered point, the product divisor has mass $3$ there. The empty list has no marks. The [sum argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandAdditive.lean) extends each weighted series by zero to the whole plane, so coincident roots cause no choice of indexing. It adds the full and critical readings separately. `sum_match` combines ordered comparisons at the individual factors without equating their finite polynomials to the product polynomial.

| Constructor | What identifies the marks |
|---|---|
| `of_product` | A strip zero predicate and equality with the list product up to the finite omissions allowed by WX-01. |
| `of_primes` | A degree-one Euler branch with the same good prime values as one twist. The higher powers follow from the linear Euler law. |
| `of_primes_squares` | A bounded Euler logarithm supported on prime powers, good-prime agreement at $p,p^2$, and exact reflection of the supplied marks. WX-01 gives agreement for $\Re s>1/3$. Reflection of both predicates covers the rest. |
| [`of_degree`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandNewton.lean) | The optional [Newton route](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeDegree.lean) assumes source degree at most $d$ and a list of length $n$. Supply `PrimeMatch` at cutoff $k>\max(d,n)$, including its high-power bound. Newton identities extend agreement to all good powers. For each point choose a larger cutoff with reciprocal below its real part. No reflection of the input marks is needed. |

**Selected objects.** Use `GrandInput.characters` for a supplied presentation and `GrandInput.other` for a separate `Completed` product with `OrderBound`. `selected_model_h4_mixed` uses the constructed statistic. `selected_h4_mixed` requires `SelectedMatch` at **every** index for the existing statistic. The assignments and comparisons remain open. `selected_mixed_budget_iff` passes these readings to WX-06. As a check on the strength of the remaining estimate, `Primitive.sparse_iff` identifies the sparse bound for all primitive translates with `DIRICHLET_GRH`. The unshifted cases suffice in the reverse transfer to the original zeros. This equivalence supplies no upper bound.

The joint check included both character targets. The optional Newton target imports the character target. Neither requires the principal moment comparison.

## 1. Object and readings

Fix one object. Write $s=1/2+z$, $c=5/2$, $B_j=c+2j$ and $\sigma_j=3+2j$. Use the following hypotheses.

1. The pole-cleared completion $\Lambda$ is entire, with $\Lambda(3)\ne0$. For $H(z)=\Lambda(1/2+z)/\Lambda(3)$ assume
   $H(z)=\omega\,\overline{H(-\bar z)}$ with $|\omega|=1$, all zeros satisfy $|\Re z|\le 1/2$, and $\log^+\max_{|z-c|\le R}|H(z)|\le C(1+R)^\theta$ for some $1\le\theta<2$. The constants may depend on the object.
2. On neighborhoods of the real ray $s\ge3$ the arithmetic formula is
   $\Lambda(s)=G(s)\exp(\sum_{n\ge2}\ell_n n^{-s})$, with $G$ holomorphic and nonvanishing there and $\sum_{n\ge2}|\ell_n|n^{-5/2}<\infty$. The coefficients are those of the Euler logarithm. The pole, conductor and archimedean factors are included in $G$.
3. The marks of this object obey $Z(s)\ \Longleftrightarrow\ H(s-1/2)=0$ for every $s$. This is an identification in both directions, including at the former poles.

Define the full reading by

$$
R_j=\Re\frac{H'(B_j)}{H(B_j)}
=\Re\left(\frac{G'(\sigma_j)}{G(\sigma_j)}
-\sum_{n\ge2}\ell_n(\log n)n^{-\sigma_j}\right).
$$

The differentiated series converges locally uniformly since the margin above $5/2$ absorbs the extra logarithm. In particular the conductor derivative remains in the reading.

For an integer $X\ge3$ put $d=\lfloor\sqrt{\log X}\rfloor$ (natural logarithm). With $w=z-c$, form a local function $U_X$ and its Taylor polynomial through degree $d$ at $w=0$.

$$
\begin{aligned}
U_X(w)&=\frac{G(3+w)}{G(3)}
\exp\left(\sum_{2\le n\le X}\ell_n n^{-3}(e^{-w\log n}-1)\right),\\
P_X(c+w)&=\sum_{k=0}^d \big([w^k]U_X(w)\big)\,w^k .
\end{aligned}
$$

In particular $P_X(c)=1$. For an explicit coefficient calculation put $p_0=1$ and use

$$
u_r=[w^r]\log\frac{G(3+w)}{G(3)}
  +\frac{1}{r!}\sum_{2\le n\le X}\ell_n n^{-3}(-\log n)^r,
\qquad
p_k=\frac1k\sum_{r=1}^k r u_r p_{k-r}.
$$

Here $1\le r,k\le d$. Differentiating $U_X=\exp(\log U_X)$ gives $p_k=[w^k]U_X$. Only the germ of the logarithm with value zero at the origin is used.

Set $\eta(v)=\max(0,\min(1,2-|v|))$. Count polynomial roots with multiplicity, including repeats. For a real test $u$ put

$$
P(X,u)=\sum_{P_X(\zeta)=0}\eta(d\,\Re\zeta)\,u(\Im\zeta).
$$

Set $P(X,u)=0$ for $X<3$. This positive linear statistic is a finite mathematical expression. It requires no oracle for the zeros of $H$ and carries no claim about floating-point root finding.

Use the [repository tests](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCompactTest.lean#L19-L42)

$$
w_B(t)=\frac B{B^2+t^2},\qquad
u_{j,N}(t)=\min(1,\max(0,N+1-|t|))\,w_{B_j}(t).
$$

Define the arithmetic reading by $A_j=\lim_{N\to\infty}\lim_{X\to\infty}P(X,u_{j,N})$.

**Readout theorem.** Under hypotheses 1–3 these limits exist, $A_j=\lim_{X\to\infty}P(X,w_{B_j})$, and the centered zero divisor of $H$ supplies $\mathrm{AxisReadout}(Z,B,R,A)$. In particular the proof derives the decomposition at every anchor. The single-limit formula uses a tail estimate beyond convergence on compact tests.

## 2. The standard automorphic case

Take a number field $K$ and a cuspidal representation $\pi$ of $\mathrm{GL}_m(\mathbb A_K)$ with unitary central character. Write $\pi=\pi_0\otimes|\det|^{i\tau}$ with normalized central character for $\pi_0$ (trivial on the diagonal positive reals). In the convention of [Harcos and Thorner, §3.1, pp. 6–7](https://arxiv.org/pdf/2303.16889#page=6), put $v=s+i\tau$, $Q=|D_K|^m N\mathfrak q_{\pi_0}$ and

$$
G(s)=[v(1-v)]^\delta Q^{v/2} L_\infty(v,\pi_0),\qquad
\Lambda(s)=G(s)L(v,\pi_0),
$$

where $\delta=1$ for the trivial degree-one representation $\pi_0$ and zero otherwise. Use the complete local factors at infinity, with the real and complex gamma conventions of that reference. The shift acts on the pole polynomial too.

The cited continuation, order-one bound, functional equation and open-strip zero location give hypothesis 1 (take $\theta=3/2$). In detail, contragredience and complex conjugation give $\Lambda_0(v)=W\overline{\Lambda_0(1-\bar v)}$ for the normalized completion. Since $1-\bar v=1-\bar s+i\tau$, reflection stays on this same object and keeps the ordinate in the $s$ coordinate. Division by $\Lambda(3)$ only changes the phase. The Euler product and the completion are holomorphic and nonzero near the ray, so their quotient $G$ is as well.

For each prime ideal $\mathfrak p$ let $q=N\mathfrak p$ and use the local parameters $\alpha_{\mathfrak p,h}$ of $\pi_0$, allowing zeros at ramified places. Expanding the Euler logarithm gives

$$
\ell_n=n^{-i\tau}
\sum_{\substack{\mathfrak p\ \mathrm{prime},\ k\ge1\\ (N\mathfrak p)^k=n}}
\frac{1}{k}\sum_{h=1}^m\alpha_{\mathfrak p,h}^k .
$$

Indeed $|\alpha_{\mathfrak p,h}|\le q$ suffices and follows already from the local factors being finite throughout $\Re v>1$ (a larger parameter would give a pole there). Thus the absolute sum in hypothesis 2 is bounded by $m\sum_{\mathfrak p}\sum_{k\ge1} q^{-3k/2}/k<\infty$, since at most $[K:\mathbb Q]$ primes lie over each rational prime. No temperedness input is needed.

For the literal nontrivial zeros in that reference, hypothesis 3 holds by the completed-zero convention. If a separate predicate uses the finite part alone on the open strip, one must also check cancellations at gamma poles. Locally the order is the sum of the orders of the factors. A finite-part zero canceled completely by a pole does not mark a completion zero. A one-way cover by another index cannot fix that mismatch.

## 3. Two estimates for the finite polynomials

**Local approximation.** For every fixed $R\ge1$ and $a>0$,

$$
\sup_{|z-c|\le R}|P_X(z)-H(z)|=o(d^{-a}).
\tag{1}
$$

Choose $0<r\le1/4$ small enough for the germ at $3$. On $|w|\le r$ the omitted part of the exponent has modulus at most

$$
2\sum_{n>X}|\ell_n|n^{-11/4}
\le 2X^{-1/4}\sum_{n\ge2}|\ell_n|n^{-5/2}.
$$

Both exponents are bounded there uniformly in $X$. Consequently $U_X(w)-H(c+w)=O(X^{-1/4})$ on that disk. Write $T_dH$ for the Taylor polynomial of $H$ at $c$. Cauchy's coefficient estimate gives, for **every** $R\ge1$,

$$
\max_{|z-c|\le R}|P_X(z)-T_dH(z)|
\le C_1 X^{-1/4}(d+1)(R/r)^d .
\tag{2}
$$

This tends to zero faster than any power of $1/d$ even for $R=2d$, since $\log X\ge d^2$. For fixed $R$ the tail of $H$ on that disk is bounded by $2^{-d}\max_{|z-c|\le 2R}|H(z)|$ by a second Cauchy estimate. This proves (1), and local uniform convergence also gives convergence of derivatives. The finite Euler expression itself is used only near $3$.

**Uniform count and tail.** For $F$ equal to $H$ or any $P_X$ with $X\ge3$, count every zero according to multiplicity. Uniformly for $T\ge1$,

$$
\#\{\zeta:F(\zeta)=0,\ |\zeta|\le T\}\ll (1+T)^\theta,\qquad
\sum_{\substack{F(\zeta)=0\\|\zeta|>T}}|\zeta|^{-2}\ll T^{\theta-2}.
\tag{3}
$$

To see this first count in $|z-c|\le R$, $R\ge1$. For $P_X$ with $R>d$ use its degree. For $R\le d$, (2) bounds the perturbation on $|z-c|\le 2R$ by a constant independent of $X,R$. The Taylor sum there is bounded by $2\max_{|z-c|\le 4R}|H(z)|$. Hence $\log^+\max_{|z-c|\le 2R}|F(z)|\ll (1+R)^\theta$ in the cases left to prove, including $F=H$.

Each of the $k$ zeros $c+b$ in the smaller disk has $b\ne0$ since $F(c)=1$. Multiply $F(c+w)$ by one factor

$$
\frac{4R^2-\bar b w}{2R(w-b)}
$$

per occurrence. The poles cancel, the boundary modulus on $|w|=2R$ is unchanged, and the modulus at zero is at least $2^k$. The maximum principle bounds $k$ as claimed. Enlarge the radius to $T+c$ to count around zero. Summing the resulting bounds on $2^k T<|\zeta|\le2^{k+1}T$ gives the second part of (3) because $\theta<2$.

## 4. Recovery of the critical trace

Let $m(z)$ be the order of vanishing of $H$ at $z$, with $m(z)=0$ whenever $H(z)\ne0$. Use the fixed measures

$$
\mu=\sum_{H(z)=0}m(z)\,\delta_{(\Re z,\Im z)},\qquad
\nu=(\mathrm{pr}_2)_*(\mu|_{\{x=0\}})
   =\sum_{H(it)=0}m(it)\,\delta_t .
$$

Here each distinct zero is listed once before weighting. They are isolated since $H(c)=1$, so these are locally finite counting measures. This restriction followed by projection is exactly the [critical trace convention](../langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean#L11-L26).

**Compact tests.** For every $u\in C_c(\mathbb R,\mathbb R)$,

$$
\lim_{X\to\infty}P(X,u)=\int u\,d\nu .
\tag{4}
$$

Take a closed disk about zero containing $|\Re z|\le2$, $\Im z\in\operatorname{supp}u$ in its interior, with no zero of $H$ on its boundary. Only polynomial roots in the disk can contribute. Around each distinct zero $z_0$ inside it take a circle of radius $d^{-2}$. Eventually these circles are disjoint and internal. On each circle $|H|\ge c_{z_0}d^{-2m(z_0)}$, by factoring out the zero. By (1) and Rouché's theorem exactly $m(z_0)$ polynomial roots lie inside, counted with multiplicity. Applying the same theorem on the outer circle accounts for all polynomial roots in the disk.

For $\Re z_0=0$ each of its roots has $d|\Re\zeta|\le d^{-1}$ and gets weight one. Its test value tends to $u(\Im z_0)$. For $\Re z_0\ne0$, eventually $d|\Re\zeta|\ge2$ and the weight vanishes. This proves (4), including multiple zeros and a possible central zero. Only finitely many distinct zeros were separated at a time.

**Resolvents.** For each fixed $B=B_j$ the sum $\int w_B\,d\nu$ is finite by (3). Apply (4) first at fixed $j,N$, then monotone convergence as $N$ increases. This gives

$$
A_j=\int w_{B_j}\,d\nu.
\tag{5}
$$

Moreover, for $N\ge2$, any contributing root in the omitted tail has $|\Im\zeta|>N$ and $|\Re\zeta|\le 2/d\le2$. Thus $w_B(\Im\zeta)\le 2B/|\zeta|^2$. By (3),

$$
0\le P(X,w_B)-P(X,u_{j,N})\ll B N^{\theta-2}.
\tag{6}
$$

The same bound holds for the limiting measure. Letting $X$ grow at fixed $N$ and then taking $N$ large proves the single-limit formula in §1. It also permits any $N(X)\to\infty$ **for this statistic and fixed $j$**. Estimate (6) does not give a rate for separating off-axis zeros in a growing disk.

## 5. The full reading and the six fields

For $B=B_j$ neither $B$ nor $-B$ is a zero of $H$. By (1) the same holds eventually for $P_X$. Factoring the finite polynomial and subtracting its logarithmic derivatives gives

$$
\frac12\left(\frac{P_X'(B)}{P_X(B)}-\frac{P_X'(-B)}{P_X(-B)}\right)
=\sum_{P_X(\zeta)=0}\frac{B}{B^2-\zeta^2}.
\tag{7}
$$

The subtraction removes a possible constant in the logarithmic derivative. The right side has a uniform tail by (3), since for $|\zeta|>2B$ the summand has modulus at most $2B/|\zeta|^2$. Inside any fixed disk of radius greater than $2B$ with zero-free boundary for $H$, the root counts and convergence from §4 apply without the window. Small fixed neighborhoods of $\pm B$ are eventually free of polynomial roots by (1). Thus the sum tends to the corresponding sum over $H$ with multiplicities.

Write $L=H'/H$. Differentiating the reflected power series gives $L(-B)=-\overline{L(B)}$. The left side of (7) therefore tends to $R_j$. To take real parts on the right, put

$$
k_B(x,y)=\frac{B-x}{(B-x)^2+y^2},\qquad
\Re\frac{B}{B^2-z^2}=\frac{k_B(x,y)+k_B(-x,y)}2
\quad(z=x+iy).
$$

On the support of $\mu$, both kernels are nonnegative and bounded by $C_B/(1+|z|^2)$ since $|x|\le1/2$. They are integrable by (3), including at $B_0=5/2$. Reflection $z\mapsto-\bar z$ preserves orders by hypothesis 1, so the two integrals agree. This proves $R_j=\int k_{B_j}\,d\mu$ without summing a conditionally convergent series of simple fractions. The $x=0$ part is exactly (5). As $x<B_j$ on the entire support,

$$
R_j-A_j=\int \mathbf 1_{\{x\ne0,\ x<B_j\}}
       \frac{B_j-x}{(B_j-x)^2+y^2}\,d\mu(x,y).
\tag{8}
$$

This is the [axis kernel and gap](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMovingAnchor.lean#L18-L19) with the required sign and scale.

| [AxisReadout field](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMovingAnchor.lean#L52-L60) | Witness for this object |
|---|---|
| divisor | The single measure $\mu$ of §4, with singleton mass $m(z)$ at the coordinates of every $z$. |
| grows | $B_j=5/2+2j$ tends to positive infinity. |
| atom | A mark gives a zero at $s-1/2$. Reflect if it is on the left. The real mass at $(\lvert\Re s-1/2\rvert,\Im s)$ is a positive integer. |
| support | Every atom comes from $s=1/2+z$ by the reverse implication in hypothesis 3. The complement of the atoms has measure zero. |
| integrable | The bound following (7) gives the first anchor and every later one. |
| gap | Equation (8) holds for each $j$ with the two independent definitions in §1. |

Taking $H,\mu,m$ gives the [centered divisor](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHDivisor.lean#L14-L26). In particular $m(z)>0$ exactly at a zero, and every mark has $\Re s\le1$. These are the inputs to [CenteredDivisor.odd_readout](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXFirst.lean#L64-L70). This direct route needs no weak evolution measure or spectral representation.

## 6. Return to the selected family

Fix [F = selectedFamilies](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L22) and write $Z_g(s)$ for the existing Grand predicate at $g$. Use these two separate identifications.

* **Object and marks.** For every selected $g$ identify its arithmetic object with the data of §1, for example $(K_g,m_g,\pi_g)$ of §2. Prove $Z_g(s)\iff\Lambda_g(s)=0$ for every $s$. Choose the realization once per $g$. Neither a map in the reverse direction from arithmetic objects to selected objects nor two covers landing at different indices give this equality.
* **Selected prime statistic.** To use the pre-existing statistic, a sufficient check is the finite identity $F.\mathrm{grand}.\mathrm{primeStatistic}(g,X,u_{j,N})=P_g(X,u_{j,N})$ for each $g,X,j,N$. An independently proved difference tending to zero at each fixed $g,j,N$ also suffices for the ordered limits. This weaker check gives neither equality at finite cutoffs nor (6) for the selected statistic.

With the first identification alone, the constructed arithmetic statistic gives the [literal H-04 type](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBTier.lean#L52-L61), which has no prime-statistic field. With both, the ordered limits may use the selected statistic itself. In either case fix

$$
b_G(g,j)=B_j,\qquad f_G(g,j)=R_{g,j},\qquad a_G(g,j)=A_{g,j}.
$$

Apply §5 at each $g$ to obtain $h_4(g)$ for exactly $Z_g$. Pass these same three sequences to [WX-06](URH_WX_TASKS/WX-06_Grand_Sparse_Bound.txt). Its cofinal upper bound is a separate problem.

**Principal index.** For the untwisted trivial character over $\mathbb Q$ the completion factor is $s(1-s)\pi^{-s/2}\Gamma(s/2)$ and $\ell_{p^k}=1/k$ for rational primes $p$, with all other coefficients zero. This completion differs from Riemann's $\xi$ by a nonzero constant, which cancels in $H$. This instance uses the same polynomial construction as every other index. No selected principal index is inferred from its existence.

The [principal moment statistic](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrincipal.lean#L43-L55) has a different finite definition. To reuse the [AHVRPNT extension](../langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean#L126-L137), one still needs its actual adapter, principal index, finite prime match, measure match and zero-statistic identity. For every other index (4) proves the content of its reconstruction field **if** its measure is $\nu_g$ and its statistic is $P_g$ on all compact tests, or has vanishing difference there. Matching just the restricted principal trace cannot identify the full reading. Under the extension and decomposition that last equality at one anchor is itself the [principal line criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHXi.lean#L27-L48).

### Reflection in revision 4

The retained [WX-04 readout](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L890-L908) implies [WX-I04](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4798-L4809) on the image route. In fact only the mark identity and functional equation are needed. Given $Z_g(s)$ with $\Re s<1/2$, take $t=1-\bar s$. Its center is $-\overline{s-1/2}$. The functional equation gives a zero there, and the reverse mark implication returns $Z_g(t)$ on the very same $g$. Hence $\Re t=1-\Re s$, supplying the Grand argument of [selected_urh_of_images](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXImage.lean#L121-L134) without a prime match.

Even the mark identity can be weakened for this argument. Suppose the selected marks are precisely the completion zeros together with an extra set $E_g$ strictly to the left of the line, for instance after checking any finite-part cancellations. Then [ReflectLeft](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXResidual.lean#L19-L27) holds **if and only if** every point of $E_g$ shares its real part with a completion zero. For sufficiency reflect that zero. For necessity the reflected mark is on the right, hence is a completion zero. Reflecting it back gives the required real part. This weaker check need not give a centered divisor for the original marks.

### What the data declaration leaves open

[LanglandsFamily](../langlands-assembly/LanglandsAssembly/LanglandsCompletion.lean#L11-L17) gives a carrier, a predicate and two statistics. [RHFamilyData](../The_end_of_rh/TheEndOfRH/Providers/Coverage.lean#L10-L19) imposes no relation between them. The update defining $F$ changes only the Dedekind component. Two checks separate the missing information.

1. With a single mark $s=1/4$, the atom field forces mass at least one at some $(1/4,y)$. Support must hold there since a positive singleton cannot be exceptional. It would require a mark of real part $3/4$, impossible. This is the [grand_no_readout example](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXResidual.lean#L190-L200).
2. Even with correct marks, the signature permits the statistic $(-1)^X u(0)$. Every $u_{j,N}(0)=1/B_j>0$, so no inner limit exists. Changing the statistic leaves all marks intact.

These are tests of what follows from the signature, without assigning either example to the selected constant. Both identifications above remain outstanding for the actual selected family.

## 7. Check with off-axis and multiple zeros

Use the repository's [pairedFactor](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHScope.lean#L63-L97) as a test of the hypotheses of §1. With $z=s-1/2$, multiply it by $G(s)=2^z$ to obtain

$$
\Lambda(s)=2^z(1-2^{1/4-z})(1-2^{-1/4-z})
=2^z+2^{-z}-2^{1/4}-2^{-1/4}.
$$

Here $\ell_{2^k}=-(2^{3k/4}+2^{k/4})/k$ for $k\ge1$ and the remaining coefficients vanish. The function has exponential type and the required reflection. Mark its zeros, whose centers are $\pm1/4+2\pi i k/\log 2$ for $k\in\mathbb Z$, each simple. Thus (4) gives zero for every compact test and $A_j=0$. The full reading at $B=B_j$ is

$$
R_j=\frac{(\log 2)(2^B-2^{-B})}{2^B+2^{-B}-2^{1/4}-2^{-1/4}}.
$$

In (8) the pair with $k=0$ alone gives $B(R_j-A_j)\ge2B^2/(B^2-1/16)>2$. Omitting $2^z$ from the completion would remove $\log 2$ from the full reading while preserving every zero, breaking the normalization.

Now multiply the completion and its factor $G$ by $z^2$. Normalization changes $H$ to $(z/c)^2 H(z)$. The double central zero adds $2\delta_0$ to $\nu$ and $2/B$ to each reading. Their gap stays unchanged. These examples test the construction and the independence of the upper bound. Neither example asserts membership in the selected or cuspidal family.
