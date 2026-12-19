# From the odd zeta sequence to Universal RH

**The verified bridge is an implication.** It starts with a positive sequence calculated from ordinary odd zeta values. For every character it measures the cancellation in the reciprocal odd samples against that same sequence. The current unconditional estimate is $8\sqrt N$ for the prefix energy. A bound by $C_\varepsilon N^\varepsilon$ for every $\varepsilon>0$ would suffice for the critical line. For the project's full Universal RH, analytic coverage of each marked zero and its reflection is also required.

[Lean entry point](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCorrelation.lean) · [Energy and multiplicity argument on paper](URH_ODD_SAMPLE_ENERGY.md) · [Earlier binomial reconstruction](OZDI_ANCHOR_STRUCTURE.md)

## 1. Which URH?

| Project source | Role here |
|---|---|
| [LanglandsAssembly.UniversalGrandRHBridge](../langlands-assembly/LanglandsAssembly/UniversalGrandRHBridge.lean#L20-L44) | `UNIVERSAL_RH_PLUS U` asserts that each marked zero of each object of a fixed family has real part $1/2$. The carrier itself supplies only an object type and a predicate. |
| [TheEndOfRH.UniversalRH](../The_end_of_rh/UniversalRH/Statement.lean) and [canonical family](../The_end_of_rh/UniversalRH/CanonicalFamily.lean) | The endpoint is an alias of that predicate. The eight tags are original, Grand, general Hecke, represented Dedekind, literal Dedekind, finite Hecke, primitive Dirichlet and motivic. Its [selected context](../The_end_of_rh/UniversalRH/AxiomaticContext.lean) uses a separate family-data axiom. |
| [Literal primitive characters](../The_end_of_rh/DirichletGRH/FromUniversal.lean) and [PLSI statement](../langlands-assembly/LanglandsAssembly/PoissonLelongCore.lean#L190-L193) | The project restricts Universal RH along a zero cover. Here we reach precisely the primitive-character conclusion directly from an estimate for each character. |
| [Li_22–Li_26](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/UNIVERSAL_RH.md) and [Li_74–Li_78](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/URH_DIRECT_MERTENS_ENERGY.md) | The former recovers exact odd samples by a digit edit. The latter seeks subpower growth of an energy formed from twisted Möbius sums. The [paper companion](URH_ODD_SAMPLE_ENERGY.md) connects these two quantities. |
| [BKQRH kernel extensions](../BKQRH_OZI/BKQRH_DUAL_HB/Spine/B14_URHProjector.lean) | Enlarging the marked family by a derivative kernel brings its own arithmetic assertion. We keep the original family fixed. |

The `OZDI_asym` package does not import `LanglandsAssembly`. The family theorems use its **unfolded** conclusion. Substitute `U.nontrivialZero` for `marked`, with index type `U.Object`. No selected family or provider is assumed to exist by that substitution.

## 2. A positive distribution supplied by the zeta sequence

For a sequence $f$ put $\Delta_k(f)=\sum_{j=0}^k(-1)^j\binom{k}{j}f_j$. There are two different inputs.

$$
 B_k=|\Delta_k(j\mapsto\zeta(3+2j))|,\qquad
 c_k(F)=\Delta_k(j\mapsto 1/F(3+2j)).
$$

For $F=\zeta$ or $L(\,\cdot\,,\chi)$ these satisfy

$$
 \frac{1}{6(k+1)}\le B_k=\sum_{m\ge1}m^{-3}(1-m^{-2})^k
 \le\frac{2}{k+1},\qquad |c_k(F)|\le B_k.
$$

The [upper](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTelescope.lean) and [lower](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHLower.lean) estimates telescope in $m$ using the two endpoints of the gap between $1-m^{-2}$ and $1-(m+1)^{-2}$. The [majorant](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMajorant.lean) is independent of the conductor. Consequently

$$
 p_k(m)=\frac{m^{-3}(1-m^{-2})^k}{B_k},\quad
 \sum_{m\ge1}p_k(m)=1,\qquad
 \frac{c_k(L_\chi)}{B_k}=\sum_{m\ge1}p_k(m)\,\mu(m)\chi(m).
$$

[`probability_total` and `twisted_average`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProfile.lean) use $n=m-1$ in Lean. In particular the entire distribution is common to every twist. No claim about irrationality, `CX_BR`, KING, or independence of the samples is needed.

This is why the [earlier rank and density tests](OZDI_ANCHOR_STRUCTURE.md) play different roles here. They select auxiliary **sample indices** $j$. The signed estimate below concerns cancellations between **integer sites** $m$ after forming the $k$th difference of the entire initial sample segment. A set of independent samples of large logarithmic density gives no quantitative error estimate for those differences by itself. The even-row reconstruction does give such an error estimate and is used in Section 6.

## 3. The missing cancellation estimate

Define two nonnegative prefix sums

$$
 V_F(N)=\sum_{k<N}(k+1)^{3/2}|c_k(F)|^2,\qquad
 W_F(N)=\sum_{k<N}\frac{|c_k(F)/B_k|^2}{\sqrt{k+1}}.
$$

* [`compare_terms`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProfile.lean) gives $W_F/36\le V_F\le4W_F$ term by term. The relative test uses only an ordinary zeta normalization.
* [`dirichlet_prefix` and `zeta_prefix`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBaseline.lean) give $V_F(N)\le8\sqrt N$ unconditionally. This estimate uses absolute values and works at every conductor.
* [`primitive_grh_of_cancellation`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProfile.lean) requires $W_F(2^n)\le C_{F,\varepsilon}2^{n\varepsilon}$ for every $n\ge0$, separately for every $\varepsilon>0$ and primitive character. The constant may depend on the character. Averaging over conductors does not meet the quantifier.

The precise gain needed is visible on a dyadic block $K\le k<2K$. The target is equivalent, up to changing constants, to a mean square for the normalized averages of order $O_{F,\varepsilon}(K^{-1/2+\varepsilon})$. Indeed, the weight throughout that block is comparable to $K^{-1/2}$, and the dyadic block bounds sum geometrically for positive $\varepsilon$. The unconditional pointwise bound on each normalized magnitude is 1.

## 4. The diagonal is already small enough

Put $u_\chi(m)=\mu(m)\chi(m)$ and $a_{k,m}=p_k(m)u_\chi(m)$. The [product of two absolutely summable series](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPairs.lean) gives an exact decomposition into ordered pairs

$
 W_{L_\chi}(N)=H_\chi(N)+X_\chi(N),\qquad
 H_\chi(N)=\sum_{k<N}\frac{\sum_m |a_{k,m}|^2}{\sqrt{k+1}},\quad
 X_\chi(N)=\sum_{k<N}\frac{\sum_{m\ne l}\Re(a_{k,m}\overline{a_{k,l}})}{\sqrt{k+1}}.
$

[`probability_max`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHAtom.lean) bounds every atom by $36/\sqrt{k+1}$. To see why, put $x=1-m^{-2}$ and $r=\lfloor k/2\rfloor$. Then $(r+1)x^r(1-x)\le1-x^{r+1}$ and $3r\le2k$, so $(k+1)^3 x^{2k}\le 8m^6$. Apply the lower bound for $B_k$. Since the probabilities sum to one and $|u_\chi|\le1$, we obtain

$
 0\le H_\chi(2^n)\le 36(n+1).
$

[`selfTerm_dyadic`, `cross_iff` and `primitive_grh_of_cross`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCorrelation.lean) remove this entire contribution. **It suffices to prove the one-sided bound**

$
 X_\chi(2^n)\le C_{\chi,\varepsilon}2^{n\varepsilon}
 \quad\text{for all } n\ge0,\ \varepsilon>0,\ \chi\text{ primitive}.
$

The signs must be kept in the inner sum. The condition is equivalent in Lean to the relative energy hypothesis. It is not assumed that each pair cancels on its own. The [paper companion](URH_ODD_SAMPLE_ENERGY.md) gives a modulus average and explains its quantifier gap.

## 5. Why this controls zeros

The construction uses a Newton expansion of the reciprocal. It is related to [Báez-Duarte's sequential criterion](https://arxiv.org/abs/math/0307215) and the [parameterized coefficients studied by Beltraminelli and Merlini](https://arxiv.org/abs/math/0609480). We specialize to the odd lattice and use a weighted absolute sum to prove convergence.

Set $z=(3-s)/2$ and $P_k(z)=\binom{z+k-1}{k}$. [`inverse_interpolate`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHInterpolation.lean) proves

$$
 \frac1{F(3-2x)}=\sum_{k\ge0} P_k(x)c_k(F),\qquad 0<x<1,
$$

whenever the inverse has an absolutely convergent Dirichlet series throughout $\Re s>1$. The [Möbius identities](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMoments.lean) give this property for zeta and every Dirichlet character of nonzero modulus. The proof sums the binomial series at $1-m^{-2}$ and justifies the exchange by absolute summability. This identifies the analytic germ on a real interval. Merely agreeing at the odd integers would not provide an interior accumulation point.

[`newton_diff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHNewton.lean) upgrades the real majorants to locally uniform control in the whole half-plane to their left. [`quarter_iff_weighted`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPower.lean) identifies the additional test $1\le x<5/4$ with

$$
 \forall\, 0<t<1/4,\qquad \sum_{k\ge0}(k+1)^t |c_k(F)|<\infty .
$$

[`Subpower.moment`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHEnergy.lean) derives this estimate from subpower growth of $V_F$. The [identity principle](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHContinuation.lean) then gives the product identity $F(3-2z)\sum P_k(z)c_k(F)=1$ on $\Re z<5/4$ away from $z=1$. Thus there are no zeros at $\Re s>1/2$ away from the possible pole $s=1$. The [primitive functional equation](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFamily.lean) reflects any left-hand zero to a right-hand zero of the inverse character.

## 6. A criterion using only rational iterates for ordinary RH

Use the [previously verified even-row iteration](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/IteratedRows.lean) $A_N(j)$ for $\zeta(2j+3)-1$. Use stage $2k$ for every argument of the $k$th difference. Then

$$
 D_k=\sum_{j=0}^k(-1)^j\binom{k}{j}\frac1{1+A_{2k}(j)}\in\mathbb Q,\qquad
 |D_k-c_k(\zeta)|\le (\zeta(3)-1)\left(2(139/216)^2\right)^k .
$$

The [diagonal estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHDiagonal.lean) uses the uniform contraction and the binomial mass $2^k$. Its base is less than one. [`diag_negative` and `diag_quarter`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHRational.lean) prove the weighted absolute sum for $D_k$ unconditionally for $-1<t<0$, and identify the test for $0<t<1/4$ exactly with the corresponding Newton condition for zeta. [`rh_of_diagonal_energy`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHEnergy.lean) gives ordinary RH from the subpower energy bound with $D_k$ in place of $c_k$. The additional bound is still a hypothesis. [`rh_of_binomial_solution`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHRational.lean) applies [`unit_eventual_unique`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/TailRigidity.lean) to replace the zeta sequence by any solution satisfying the unit odd rows and eventually satisfying the even rows. The weighted estimate is still required.

This use of the iteration varies the sampled coordinate inside a whole binomial difference. The earlier [fixed-site trace obstruction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorIteration.lean) concerns errors at a single coordinate.

## 7. The universal implication and its scope

[`universal_of_cancellation`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProfile.lean) takes a fixed marked-zero predicate and a collection of functions $F_a$. For each function, it requires a reciprocal Dirichlet series on $\Re s>1$, nonvanishing there, differentiability on $\Re s>1/2$ away from $1$, and the relative energy estimate. For every marked $s$ it requires actual zeros $F_a(s)=F_b(t)=0$ away from $1$, with $\Re t=1-\Re s$. The two functions may differ.

Its conclusion is exactly $\forall L,\rho,\ U.\mathrm{nontrivialZero}(L,\rho)\Rightarrow\Re\rho=1/2$ after substitution. The coverage hypothesis needs no prior knowledge of which side a zero lies on. The primitive sector supplies the reflection internally and still needs the cancellation estimate. The other tagged sectors still need their own realization and estimates. In particular, ordinary odd zeta values alone do not exhaust the objects of the selected family.

Section 8 of the [paper argument](URH_ODD_SAMPLE_ENERGY.md) gives another way to approach this step. If the direct series also converges absolutely on $\Re s>1$ and the continuation has polynomial growth on vertical strips and at most a simple pole at $1$, then a subpower **subsequence** for each object suffices. A smooth Mellin cutoff uses the direct series to test a hypothetical zero against the reciprocal samples. This variant still needs the two-sided coverage. It has not been checked by Lean.

## Worker 1 evidence

The [energy criterion at 14308d23bdc1](https://github.com/randogelist/attack-on-stokes/commit/14308d23bdc159b40c9bdf74a72c7644fb91530f) passed [native work on leaner-e-01](https://github.com/randogelist/test/actions/runs/50523479846/job/155893842972). The [normalization and the universal implication](https://github.com/randogelist/test/actions/runs/50524083317/job/155895707486) passed at [d98ec1ce21d7](https://github.com/randogelist/attack-on-stokes/commit/d98ec1ce21d73bba08ceb2ec9f3c9df9c7a4a73e). The [final source at 9eefb3f233f5](https://github.com/randogelist/attack-on-stokes/commit/9eefb3f233f5d3ba154457723ebac4dbf4e0b58a) was checked by [this Worker 1 job](https://github.com/randogelist/test/actions/runs/50525346448/job/155899702294) from [this immutable request](https://github.com/randogelist/test/blob/b58be26ad7d6ae929c01144d287a98401e1996a0/requests/dai-anchors-urhreal-9eefb3f233-e01.json). The target was `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCorrelation:leanArts`. Its printed endpoint dependencies are `propext`, `Classical.choice` and `Quot.sound`. All hypotheses displayed above remain in the statements. These are native work receipts, with no claim of final certification or database admission.
