# Conditional closure for the selected Universal RH family

The conclusion of [`selected_urh_of_odd_primes`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrimeClosure.lean) is the existing `TheEndOfRH.UNIVERSAL_RH TheEndOfRH.RHAxioms.selectedUniversal`. There is no premise asserting RH, Grand RH, Universal RH, Master, or OZDI. The hypotheses on coverage, reconstruction and prime estimates are substantial. In particular, the arithmetic comparison is **equivalent** to the remaining zero-line problem under the specified structural data. No proof of the comparison for all objects is supplied.

The [polynomial root-count derivation](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY.md) gives a separate arithmetic route to the literal Dedekind line law. It identifies the remaining prime estimate after the principal contribution has been supplied. The [B-Tier text](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt) includes the proof, the assumptions for applying it to URH and the Lean endpoint index. The estimate remains open.

The [joint grid and arithmetic applications](URH_JOINT_CLOSURE.md) combine the two covers with a single Grand arithmetic image. That guide lists the exact residual comparison, the fixed-statistic alternative, and the Leaner 1 evidence for this separate target.

The [OZDI package](../OZDI_asym/lakefile.toml) now depends on the local `TheEndOfRH` package. This lets the proofs import the actual family and the Langlands assembly, including the Poisson–Lelong adapter and AHVRPNT family reconstruction. The [earlier mapping](URH_DIRICHLET_REDUCTION.md) describes the stage before these imports.

| Lean entry point | When to use it |
|---|---|
| [`selected_urh_of_odd_primes`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrimeClosure.lean#L29-L38) | Full logarithmic derivative available for Grand and motivic objects |
| [`selected_urh_of_factors`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditional.lean#L45-L57) | Both sectors have normalized Dirichlet series and separately identified completion factors |
| [`selected_urh_of_ahvrpnt`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditional.lean#L79-L90) | Motivic zeros are covered by Grand and a Grand AHVRPNT family extension is supplied |
| [`selected_urh_iff_gamma`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHGamma.lean#L97-L108) | Same cover and reconstruction with explicit gamma data, giving an equivalence |

## Which hypothesis does what?

| Input | Use |
|---|---|
| The project's `New.grh` and primitive Dirichlet theorem | Discharge the original and Dirichlet tags, both primitive characters |
| [`DownwardProviders`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCanonical.lean) | Pass from Grand to general Hecke, to literal Dedekind, then to finite Hecke through a class-field product |
| [`GlobalPLSIAdapter`](../langlands-assembly/LanglandsAssembly/PoissonLelongTopLevel.lean#L21-L35) | Identify the marked zeros in both directions with zeros of an entire centered completion |
| [`ResolventDecomposition`](../langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean#L50-L58) | At each odd anchor, give an exact nonnegative off-axis integral and the required integrability |
| [`OddReconstruction`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrimeTest.lean) | Require prime-statistic convergence only on the countable tests below. `fromAHVRPNT` derives the limits from the existing [family extension](../langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean#L124-L158) |
| [`GammaExpansion`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHGamma.lean) | For the gamma specialization, identify the completion on a right half-plane by finite parameters and a normalized Dirichlet series |

The [eight-tag family](../The_end_of_rh/UniversalRH/CanonicalFamily.lean#L15-L41) is fixed by [`selectedUniversal`](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L26). The two Dedekind tags refer to the same literal carrier. Under the three downward providers, `selected_iff_grand_motivic` proves that precisely the Grand and motivic line laws suffice together and both follow from URH. These providers are theorem arguments. They are the statements used at the RHAX01, RHAX02 and RHAX04 positions. No all-field continuation, Brauer or cyclotomic axiom is used. A separate [degree-one result](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCanonical.lean#L65-L78) now lands directly at `DedekindFieldRH`.

## The arithmetic comparison

For object $i$, let $F_i$ be the centered completion. Put $B_j=5/2+2j$ so that $B_j+1/2=3+2j$. The real test at index $N$ is

$$
u_{j,N}(t)=\min(1,\max(0,N+1-|t|))\,\frac{B_j}{B_j^2+t^2}.
$$

Write $P_i(X,u)$ for the prime statistic with cutoff $X$. The general version [`selected_iff_prime`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrimeClosure.lean) uses $R_i(B)=\Re(F_i'(B)/F_i(B))$ and requires

$$
\forall i,\quad \exists^\infty j,\quad \exists N,\quad \exists^\infty X,
\qquad B_j\big(R_i(B_j)-P_i(X,u_{j,N})\big)\le 1 .
$$

Here $\exists^\infty$ means arbitrarily large natural indices. A single $N$ can be chosen **before** the unbounded sequence of $X$. The anchors, test radii and cutoffs can all vary by object. The theorem applies separately to the Grand and motivic objects. The Grand statistic is matched to `selectedFamilies.grand.primeStatistic` in the forward closure from estimates. A represented motivic strip family has no intrinsic prime statistic, so a separate reconstruction must provide one.

### Why one test at each good anchor suffices

1. [`testIntegral_le` and `testIntegral_tendsto`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCompactTest.lean) prove that the critical-trace integrals of these compact functions are bounded by the critical resolvent and converge to it. This uses dominated convergence for fixed $j$.
2. Take the prime-statistic limit at fixed $j,N$ along the good cutoffs. The upper bound survives, and replacing the minorant integral by the larger critical resolvent preserves its direction.
3. [`divisorOfPLSI` and `movingReadout`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHReadout.lean) use [integer multiplicity, reflection and support](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHDivisor.lean). A single off-axis zero yields an atom of mass at least one at $(x,y)$ with $x>0$. For $B>x+y^2/x$ its contribution to the scaled gap is at least $B(B-x)/((B-x)^2+y^2)>1$. Hence every sufficiently large anchor would fail.
4. Conversely, if all marked zeros lie on the line, the gap vanishes. At each fixed anchor first choose a large enough test radius, then take sufficiently large prime cutoffs. This proves [the reverse implication](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrimeTest.lean) without interchanging limits.

## Removing the completed function from the inequality

[`selected_urh_iff_gamma`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHGamma.lean) assumes in addition that **every marked motivic zero is covered by Grand**. This direction of coverage is stronger than the existing inclusion of motivic objects in Universal. It lets us use only the Grand reconstruction. On some right half-plane write

$$
F_i(z)=H_i(z)\sum_{n\ge1}a_i(n)n^{-(z+1/2)},\qquad
H_i(z)=p_i(z)e^{b_i z}\prod_{k=1}^{d_i}\Gamma_{\mathbb R}(z+1/2+\mu_{ik}),
$$

where $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$, $p_i$ is a polynomial, $b_i$ is real, $a_i(1)=1$ and the series converges absolutely somewhere. Set $Q_i(B)=\Re(H_i'(B)/H_i(B))$.

[The series limit](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSeriesTail.lean) isolates the index-two coefficient after differentiation kills the index-one term. The derivative decays fast enough to absorb $B_j$, while the series tends to one. The [factorization proof](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHNormalization.lean) therefore yields

$$
 B_j\big(R_i(B_j)-Q_i(B_j)\big)\longrightarrow 0 .
$$

Under the stated providers the resulting equivalence for the selected family is

$$
\mathrm{URH}
\iff
\forall i\in\mathrm{Grand},\quad
\exists c_i<1,\quad \exists^\infty j,\quad \exists N,\quad \exists^\infty X,
\qquad B_j\big(Q_i(B_j)-P_i(X,u_{j,N})\big)\le c_i.
$$

The [strict slack](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFactorTest.lean) absorbs the vanishing series contribution. In the converse direction from the line law, $c_i=1/2$ works. No zero sum, completed logarithmic derivative, or arithmetic limit appears on the right. The comparison still has to be proved from genuine arithmetic data. The generic family structures do not by themselves identify a statistic with the intended prime-power formula.

Without the extra motivic cover, [`selected_urh_iff_factors`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditional.lean) gives a two-sector version for general completion factors. Such a factor needs independent identification to yield an arithmetic problem. Choosing the whole completion as the factor with a unit series would leave the original logarithmic derivative in place.

## Scope of verification

[Source 363f9342dbaf](https://github.com/randogelist/attack-on-stokes/commit/363f9342dbaf525e3474895eec5c5d050a1ec0d9) · [Worker 1](https://github.com/randogelist/test/actions/runs/50537265077/job/155936932796) · [Immutable request](https://github.com/randogelist/test/blob/502e1899513aa0ec1ed9beda7f05ae60e276aa11/requests/dai-anchors-clfifth-363f9342db-e01.json) · [Earlier check of the prime closure](https://github.com/randogelist/test/actions/runs/50536338113/job/155934065475)

The `URHGamma` target reaches 81 project `URH` modules. Its final axiom reports cover 19 declarations with only `propext`, `Classical.choice` and `Quot.sound`, and seven selected-family declarations that additionally depend on the existing `RHAX00_FAMILY_DATA`. That declaration fixes the represented family. It supplies no zero-line proof. The checks are native work passes for the stated commits. They do not prove the hypotheses, certify the upstream project independently, or establish that the represented families exhaust all intended arithmetic objects.
