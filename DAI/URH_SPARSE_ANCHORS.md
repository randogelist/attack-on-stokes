# Sparse correlation tests and one common omitted site

[Earlier URH bridge](URH_ODD_SAMPLE_BRIDGE.md) · [Earlier rank tests](OZDI_ANCHOR_STRUCTURE.md) · [Growth classification on paper](URH_ODD_ROW_RIGIDITY.md)

The [signed test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHAnchors.lean) needs only $M$ values to estimate a prefix of $M^2$ normalized energies. The error is logarithmic, uniformly over Dirichlet characters. An admissible choice may be made separately at each cutoff. The [tail theorem](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailBridge.lean) allows the ordinary zeta test to be reconstructed after discarding all the corresponding original samples and one further site. The [obstruction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHObstruction.lean) uses unconditional decay of the true differences to exclude the two-wave counterexamples.

**Open estimates.** There is no proof here of the required cancellation for an arbitrary fixed primitive character. For the full universal predicate one also needs an analytic realization of its marked zeros on both sides. A test for a single prescribed irrationality still needs an arithmetic rank argument.

## 1. One sample in each interval between squares

Let $q\ge1$ and let $\chi$ be a character modulo $q$. Put

$$
 \Delta_k f=\sum_{i=0}^k(-1)^i\binom{k}{i} f_i,\qquad
 B_k=\left|\Delta_k(j\mapsto\zeta(3+2j))\right|,\qquad
 c_k=\Delta_k(j\mapsto1/L(3+2j,\chi)).
$$

The [positive profile](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProfile.lean) supplies the following weights and identity.

$$
 p_k(m)=\frac{(1-m^{-2})^k}{m^3 B_k},\quad
 a_{k,m}=p_k(m)\mu(m)\chi(m),\quad
 \sum_{m\ge1}p_k(m)=1,\quad
 \sum_{m\ge1}a_{k,m}=c_k/B_k.
$$

Put $r_k=|c_k|/B_k$ and define the relative energy and the new **unweighted** signed score

$$
 W_\chi(N)=\sum_{k<N}\frac{r_k^2}{\sqrt{k+1}},\qquad
 S_\chi(k)=\sum_{m\ne l}\Re(a_{k,m}\overline{a_{k,l}}).
$$

The sum is over ordered pairs of positive integers. Lean indexes the sites by $m-1$. The score can be negative. For any choices $j^2\le a(j)<(j+1)^2$, the theorem [`anchor_error`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHAnchors.lean) proves

$$
 \boxed{\displaystyle
 \left| W_\chi(M^2)-2\sum_{j<M}S_\chi(a(j))\right|
 \le 3240\sum_{j<M}\frac1{j+1}.}
 \tag{1}
$$

There is no uniformity requirement on the selections across cutoffs, exponents or characters. Taking $a(j)=j^2$ works too. Two choices at the same cutoff have signed totals differing by at most $3240 H_M$ by (1). Thus optimizing the choice cannot hide a power-sized excess. Each score is an infinite absolutely convergent sum at a fixed index. The reduction counts tested orders and makes no complexity claim about numerical evaluation.

### Where the error comes from

1. [`moment_step`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHVariation.lean) bounds $|c_{k+1}-c_k|$ and $|B_{k+1}-B_k|$ by $8/(k+1)^2$. Differencing at a node $x=1-m^{-2}$ adds a factor $1-x$. Use $(r+1)x^r(1-x)\le1-x^{r+1}$ with $r=\lfloor k/2\rfloor$ and reuse the earlier bound on $B_r$.
2. [`SmoothMoments.ratio_step` and `in_window`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWindow.lean) give $|r_{k+1}-r_k|\le96/(k+1)$ and variation at most $1536/(j+1)$ for $r_k^2$ within one square interval.
3. [`window_scale`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHScale.lean) bounds the error in replacing $(2j+1)/\sqrt{k+1}$ by 2. [`SmoothMoments.block`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHQuadrature.lean) then replaces an entire interval by $2r_{a(j)}^2$ at cost at most $3074/(j+1)$.
4. Subtract the equal-index contribution using [`selfTerm_bound`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCorrelation.lean). [`block_pairScore`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHQuadrature.lean) absorbs this cost into $3240/(j+1)$. [`square_blocks`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSquares.lean) partitions the prefix exactly.

### Consequence on paper for a fixed primitive character

Let $\beta_\chi$ be the larger of $1/2$ and the supremum of the real parts of its nontrivial zeros, with value $1/2$ if there are none. Write $T_a(M)=\sum_{j<M}S_\chi(a(j))$. Combining (1) with Sections 1 and 6 of the [earlier energy argument](URH_ODD_SAMPLE_ENERGY.md) gives, uniformly over all permitted choices,

$$
 \lim_{M\to\infty}
 \frac{\log(1+\max\{0,T_a(M)\})}{\log M}
 = 2\beta_\chi-1.
$$

Indeed $W_\chi(M^2)$ has this exponent by the two-sided comparison with the original energy. When the exponent is positive, the logarithmic error in (1) is negligible at every sufficiently large cutoff. When it is zero, the upper bound from (1) and nonnegativity of the displayed quotient suffice. In particular any zero of real part $b>1/2$ forces $T_a(M)\gg_{\chi,b,\rho} M^{2b-1}$ eventually for every choice, by the earlier individual-zero lower bound. On this paper argument even a subpower subsequence would suffice. The Lean implication below uses the stronger density hypothesis.

## 2. Selecting cutoffs by logarithmic density

Write $\underline d_{\log}$ for the project's [lower logarithmic density](../OZDI_asym/OZDI_asym/LogarithmicDensity/Projection.lean). [`log_cover_of_margin`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHLogCover.lean) gives

$$
 \underline d_{\log}(P)>1/d
 \quad\Longrightarrow\quad
 \forall N\text{ sufficiently large},\quad [N,N^d]\cap P\ne\varnothing
$$

for every positive integer $d$. Otherwise at $N^d$ the weighted numerator could be at most $1+\log N$. In particular, a lower density of at least $1/2$ allows $d=3$.

For a fixed character consider the following [`FrequentTest`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFrequency.lean). For **each** $\varepsilon>0$ there must exist a positive integer $d$ and $C\ge0$ such that

$$
 \underline d_{\log}\left\{M:\ \exists\,a,\quad
   \sum_{j<M}S_\chi(a(j))\le C M^{\varepsilon/d}
 \right\}>1/d.
 \tag{2}
$$

The choices satisfy the square interval condition for every $j<M$. Both $d$ and the successful set may change with $\varepsilon$. The inequality is one-sided. The lower density is taken over **prefix lengths** $M$.

[`frequent_anchors_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHAnchors.lean) proves that (2) is equivalent to the original `CrossBound χ`. The key is to apply monotonicity to the nonnegative energy in (1). The signed score itself need not have monotone partial sums. Starting at $N$, take a successful $M\le N^d$, so $M^{\varepsilon/d}\le N^\varepsilon$. The harmonic error is absorbed by [`harmonic_subpower`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHLog.lean). Conversely [`cross_all_anchors`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHAnchors.lean) bounds every selection at every cutoff once the original estimate holds.

**For primitive Dirichlet GRH**, [`primitive_grh_of_frequent_anchors`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHAnchors.lean) applies this separately to each primitive character. Averaging over conductors would change this quantifier.

**For a fixed universal family**, [`universal_of_frequent`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelection.lean) takes the unfolded marked-zero predicate. Each analytic function can use full prefix energy on logarithmically frequent cutoffs or the sampled squared ratios if the coefficient and step bounds in `SmoothMoments` hold. The reciprocal series, nonvanishing on $\Re s>1$, differentiability on $\Re s>1/2$ away from 1, and realization of each marked zero and a reflected zero are explicit inputs. The functions need not share one set of successful cutoffs.

### Applying the project's earlier density theorem

[`tests_on_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHLogTransfer.lean) specializes (2) to any one set of positive lower logarithmic density. On such a set it suffices to obtain the signed estimate eventually for every positive exponent, with a constant depending on the exponent. There are two concrete applications.

* [`primitive_grh_half_local`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHLogTransfer.lean) uses [`OZDI_LOGARITHMIC_DENSITY_half_local`](../OZDI_asym/OZDI_asym/LogarithmicDensity.lean). Under its projection and frequency hypotheses, the cutoffs with $\zeta(2M+3)$ transcendental suffice, provided the signed estimate holds there for each primitive character.
* [`power_and_cross_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHLogTransfer.lean) uses [the two-direction test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/PowerDensity.lean). Assuming positive lower log density of transcendental sites, irrationality of a fixed $Z_k=\zeta(2k+3)$ together with `CrossBound χ` is equivalent to positive lower log density of the power-test successes for $k$ together with the signed estimates restricted to those successes. The density clause prevents a vacuous bound on an empty set.

The density inputs select where to prove cancellation. They supply no such estimate by themselves.

## 3. One common omission for a whole finite prefix

Fix $B$ and omit any $n>B$. Keep only the centered samples $x_j=Z_j-1$ with $j>B$ and $j\ne n$. [`reconstruct`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHReconstruction.lean) zeros the discarded entries and makes $B+1$ simultaneous updates. At position $k\le B$ the earlier [two rational binomial identities](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/OmittedAnchors.lean) read only higher positions other than $n$. Once these are exact, the two readings are

$$
 U=Z_k+aZ_n,\qquad V=Z_k+bZ_n,\qquad a\ne b .
$$

The slopes are rational, so $(aV-bU)/(a-b)-1$ gives $x_k$. Each sweep extends exactness down by one site. [`reconstruct_congr`, `reconstruct_omitted` and `reconstruct_eq_of_ne`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHReconstruction.lean) prove that discarded input values have no effect, that the missing position stays zero and that all other outputs are correct. These are exact infinite sums. No truncation or numerical stability theorem is asserted.

At cutoff $M$ use $B=M^2$. Both the numerator and denominator of every selected ordinary zeta ratio use indices at most $B$. [`tailRatio_eq` and `tailSample_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailBridge.lean) recover the analytic test exactly. [`rh_of_tail_tests`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailBridge.lean) derives ordinary RH if these reconstructed **squared ratios** pass the frequent test. It allows arbitrary late omissions and has no `CX_BR` hypothesis. A separate [rational diagonal criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelection.lean) uses the old even-row iteration.

### Where CX_BR adds information

For any prescribed bounds $B(M)$, [`common_omission`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCommonOmission.lean) applies [`CX_BR.exists_trace_schedule`](../secondgen/PreLean/Spine/Admission/PAHVRBRTraceSchedule.lean) with

$$
 W_M=\operatorname{span}_{\mathbb Q}\{1,Z_0,\ldots,Z_{B(M)}\}.
$$

The centered multiplier is a rational affine function of $Z_{\sigma(M)}$ with nonzero slope. Escape from $W_M$ forces $\sigma(M)>B(M)$ and $Z_{\sigma(M)}\notin W_M$. **One omission at each stage works for all earlier targets at once**, with no exceptional stage. For this omission every $k\le B(M)$ satisfies

$$
 Z_k\notin\mathbb Q\quad\Longleftrightarrow\quad
 1,U,V\ \text{are linearly independent over }\mathbb Q.
$$

[`common_tail_bridge`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailBridge.lean) combines the arithmetic and analytic tests on the identical retained tail. Soundness of a successful rank test requires no rank hypothesis. The schedule changes with $M$ and no density or growth bound on $\sigma$ is needed.

## 4. A rigidity test that the previous counterexamples fail

[`zeta_vanishing`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHShift.lean) proves $\Delta_k(1/Z)\to0$ from the unconditional bound on the actual sequence. Shifts of any sequence preserve this decay because the shifted differences are $\Delta_k f-\Delta_{k+1}f$. If a discrepancy is strictly alternating from some point on, shifting past the exceptional prefix makes every term of the transformed discrepancy have the same sign. The zeroth term gives a fixed nonzero lower bound in absolute value.

[`wave_tail_sign`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWaveSign.lean) gives exactly this alternation for the [two-wave models](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/OddRowModel.lean) whenever the coefficient changing the target is nonzero. Taking reciprocals of positive values reverses the sign of the discrepancy. [`model_excluded` and `model_fixed_site`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHObstruction.lean) therefore exclude every such change from sequences with vanishing reciprocal differences. This is a genuine extra constraint on the earlier models. It supplies no irrationality conclusion for the surviving true coordinate.

The [paper proof](URH_ODD_ROW_RIGIDITY.md) extends the argument to all nonnegative half-scale solutions under a growth condition. It gives the exact threshold $3\pi^{2/3}$ for $\limsup k^{-1/3}\log(1+|\Delta_k f|)$ below which no anchor is needed. Its complex continuation and Fourier classification remain outside the checked Lean results.

## Native work evidence

* [Adaptive correlation criterion at e999c5d36c1c](https://github.com/randogelist/attack-on-stokes/commit/e999c5d36c1ca154ddc94003f334e4baabd84b69) passed [Worker 1](https://github.com/randogelist/test/actions/runs/50526571588/job/155903505963).
* [Common tail bridge at 5c7cae256487](https://github.com/randogelist/attack-on-stokes/commit/5c7cae2564876de6b7e52e9a7752287b4a16a6ac) passed [Worker 1](https://github.com/randogelist/test/actions/runs/50527304191/job/155905785205).
* [Final source at 05dc3c1840c6](https://github.com/randogelist/attack-on-stokes/commit/05dc3c1840c67eb0d39ad0b97ca5acb4ab511116) passed [Worker 1](https://github.com/randogelist/test/actions/runs/50527761421/job/155907208137) under [this immutable request](https://github.com/randogelist/test/blob/4ec814ec90b19d465e42cb1c94a4d241a4527893/requests/dai-anchors-wavesign-05dc3c1840-e01.json). The final target `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHObstruction:leanArts` imports the preceding work. The printed dependencies of the final five declarations are `propext`, `Classical.choice` and `Quot.sound`. All explicit assumptions remain in force. These checks cover native work only. They do not establish final certification or database admission.
