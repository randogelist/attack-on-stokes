# WX-06 / WX-I06 · One even reading and exact pole subtraction

**PreLean pass 4.** The Lean source takes its tests from [register revision 8](URH_CONDITIONAL_CLOSURE_B-TIER.txt), especially §§44, 59 and 65.2. The [check target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PolarCheck.lean) passed the [Worker 2 check](URH_WX_NATIVE.md) via `URHWXExtensionCheck` at `32785d4522`. The seven selected suppliers remain open.

**[Pass 5 · One-sided real prefixes](URH_WX06_PREFIX_PRELEAN.md)** prepares the positivity argument for (65.1) and the weighted variant at the same sampled identity. The discussion below records the earlier even-reading route.

## 1. Which route fits the available data?

All routes keep the selected families and the original right-zero transfer. Let $I^*$ be `residualImage S I`. The table lists inputs on each $d\in I^*$, in addition to that transfer. Here $C$ denotes a `CayleyHolomorphicContinuation`. The larger package $P$ adds the prime–Laguerre identity and absolute moment to $C$.

| Available input | Apply | Obtain |
| --- | --- | --- |
| $P$ and `ResidualProbes P I EvenTest` | `ResidualProbes.even_estimate`, then `GrandImage.of_even` | The exact energy and radius fields |
| $P$ and `ResidualProbes P I EvenSpan` | `ResidualProbes.of_even_span cx` | The preceding input, conditional on primitive sharp reconstruction |
| $P$, finite pole product with analytic unit, local Euler law, one even bound | `imageEstimate_of_even_poles` | Energy with initial convergence from $P$ |
| $C$, the same pole and Euler data, initial convergence, one even bound | `EvenPoleTest.disk_nonzero` | Exclusion of transferred right zeros |
| $C$, the same pole and Euler data, both bounds of [pass 3](URH_WX06_PROBES_PRELEAN.md) | `FinitePoleTest.disk_nonzero` | The same exclusion, with initial convergence derived from the bounds |
| $C$, matched primitive character, one even cell comparison and reconstruction for that character | `CharacterModel.nonzero_of_single_cell` | The same exclusion, with the Euler law and initial convergence supplied by Mathlib |

The direct route only needs $C$ because it uses `continuation_rightZeroReadout` at the transferred point. It gives the exact WX-06 inequality via `selected_grand_sparse_of_poles` and the WX-04 readouts. For WX-I06 callers requiring a `GrandImage`, keep $P$ and use the energy adapters. A direct zero exclusion alone does not construct $P$.

## 2. Why one real component suffices

Write $F$ for the actual regularized continuation on the disk, $s=\phi(w)=3+5w/(1-w)$, and $H^\#(w)=\overline{H(\bar w)}$. The even reading gives

$$
|\Re E_n|\ll_\varepsilon (n+1)^{1/2+\varepsilon}
$$

by the [existing inverse probe](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Probes.lean) and `probeVariation.1`. The real sequence $T_n=E_n+\overline{E_n}$ therefore satisfies the full square-root estimate. We make no inference about the size of $\Im E_n$.

Start with the exact `MellinMatch` of pass 3. It gives, near zero,

$$
F'=F(A-\phi'\phi L_E(\phi+1)).
$$

At every point of absolute summability, conjugation preserves the norm of the terms and gives

$$
L_T(s+1)=L_E(s+1)+\overline{L_E(\bar s+1)}.
$$

Consequently $V=FF^\#$ satisfies $V'=V(A+A^\#-\phi'\phi L_T(\phi+1))$ there. Its coefficient is analytic throughout the disk by `SquareRootError.analytic`. The reflection acts on functions. No dual datum is needed.

**Totalized series.** At a point where $L_E$ is not summable, Mathlib's `LSeries.eq_zero_of_not_LSeriesSummable` gives $F'=FA$ instead. On a punctured neighborhood of zero at least one of these two analytic equations holds arbitrarily close to zero. Apply `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` to that equation and then the project's [analyticODE_zeroFree](../langlands-assembly/LanglandsAssembly/GrandRHTaylorObstruction.lean). Both $F(0)$ and $V(0)$ are nonzero. Either equation excludes every disk zero of $F$. This proves the claimed implication on paper even when no growth assumption was made on the input main term.

The source endpoint is `MellinMatch.nonzero_of_even`. It addresses the even-reading consequence in §65.2. The weaker one-sided prefix-average condition (65.1) would require a further positivity argument.

## 3. Constructing the correction from a finite pole list

Let $B$ be the pole list, with repetition for multiplicity and $\Re\beta\le1$. The empty list is allowed. Assume agreement near 3 of the actual pole factor with $U(s)\prod_{\beta\in B}(s-\beta)$, where $U$ is analytic and nonzero on $\Re s>1/2$. This is `PoleGerm`. Also require the actual local law $-L'/L=D$ for the von Mangoldt series of the same datum. These two hypotheses supply the local logarithmic derivatives. No nonvanishing of the standard $L$ away from the center is assumed.

Use the discrete main term and error

$$
M_N^*=\sum_{2\le n\le N}\sum_{\beta\in B}n^{\beta-1},
\qquad E_N=\sum_{2\le n\le N}v_n-M_N^*.
$$

Put $\zeta_0(t)=\zeta(t)-1/(t-1)$ with its removable value filled by the derivative of the extended residue product. Define

$$
Z_B(s)=\sum_{\beta\in B}(\zeta_0(s+1-\beta)-1),\qquad
P_B(s)=\sum_{\beta\in B}\frac1{s-\beta}.
$$

The subtraction of one inside each summand accounts for starting at $n=2$. The [pole row calculation](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PoleList.lean) gives $P_B+Z_B$ near 3. Only $Z_B$ is continued as an entire function.

For a cumulative sequence $H$ with $H_0=0$ form

$$
\mathcal A_H(s)=\sum_{n\ge1}H_n(n^{-s}-(n+1)^{-s}).
$$

The power step costs at most $|s|n^{-\Re s-1}$. On compact subsets of $\Re s>1/2$ the [majorant](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06AbelAnalytic.lean) is a constant times the norm series of $L_H(a+1)$ for some $a>1/2$. A square-root estimate on $H$ is enough. On $\Re s>2$, telescoping gives $\mathcal A_H=L_{\Delta H}$. The boundary term $H_N N^{-s}$ tends to zero there. Absolute summability of the increments follows by subtracting the absolutely summable Abel terms from $H_n n^{-s}$ to obtain $H_n(n+1)^{-s}$.

* **Two readings.** Use $H=E$. The decomposition is $D=P_B+Z_B+\mathcal A_E$. This supplies the sampling correction required by pass 3 as
  $R(w)=(\mathcal A_E(s)+Z_B(s))/s-L_E(s+1)$.
  The denominator never vanishes in the disk. `PoleGerm.mellin` constructs the old center identity. No circular use of a zero-free disk occurs.
* **One even reading.** Use $H=T=2\Re E$. Start with summability of the actual prime row near 3. Subtract the pole row, reflect and use the exact Abel identity only for the combined increments $2\Re\Delta E$. If $G(w)=U'(s)/U(s)-Z_B(s)$, the product equation is
  $V'=V\phi'(G+G^\#-\mathcal A_T(\phi))$.
  This is the [reflected product argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06EvenProduct.lean). It never needs a square-root estimate for complex $E$.

The original continuous term in §44 is also available for the two-reading route. On $[n,n+1]$ with $n\ge1$, the derivative of $x^{\beta-1}$ has norm at most $|\beta-1|/n$. Replacing the cell integral by the right endpoint costs at most $2|\beta-1|/(n+1)$. Weighting changes this to a summable $O(n^{-3/2})$ tail. `finitePoleTest_of_continuous` applies this comparison to the sum of the unit integrals. The level-one pole has exactly zero cell error.

## 4. Arithmetic scope and the selected root

For the primitive character branch, supply coefficient equality for $n\ge2$, the local standard-function match at 3 and the pole-factor match. The source derives the Euler law from `DirichletCharacter.LSeries_twist_vonMangoldt_eq` and the initial absolute convergence from `LSeriesSummable_twist_vonMangoldt`. The discrete main term is $\mathbf1_{q=1}\max(N-1,0)$. The single input `CellMatch χ f (evenReading (characterError χ))` includes the sign, normalization and cell errors for the actual test. Its proof for the Fourier test of §59 is still a paper argument. `SharpReconstruction χ` is an explicit hypothesis. The general primitive-character route takes `cx` explicitly.

The mixed route uses one chosen branch per residual datum. `selected_grand_sparse_of_mixed_poles` returns the exact budget with the supplied WX-04 readouts. `selected_urh_of_mixed_poles` uses the concrete downward providers, reflection from the PLSI adapter, and the motivic order cases. The new constructors do not give selected-family coverage or a prime estimate on any unmatched residual object. The one-sided average, positive combinations of different data, and the Galois tower in revision 8 are outside this source pass.

[Source order and evidence](URH_WX06_PRELEAN_PREFIX.txt) · [Task](URH_WX_TASKS/WX-06_Grand_Sparse_Bound.txt) · [Check file](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PolarCheck.lean)
