# OZDI_Density_One via separated samples

The [moving-box statement](OZDI_Density_One.md) uses the same shift $r$ in every jet, and permits a different integer polynomial at every shift. The [Lean entry point](../OZDI_asym/OZDI_asym/DensityOne/SeparatedDensity.lean) is `Secondgen.Admission.OZDI_Density_One_by_separated_samples`. It has the same conclusion as the main entry point. The two arguments share the shell and offset estimates. This version recovers coefficients directly from small samples of a weighted exponential sum.

At $r\ge3$ let $d_r=\lfloor\sqrt{\log\log r}\rfloor$ and let $Z_r$ have entries $\zeta^{(m)}(2r+2k+3)$ for $0\le k,m\le d_r$. On one set of shifts of natural density one, every nonzero integer polynomial in these entries with total degree at most $d_r$ and maximum coefficient height $H(P)\le\exp(r/\log r)$ satisfies

$
 |P(Z_r)|> H(P)(\log r)^{-r}.
$

The [Lean statement](../OZDI_asym/OZDI_asym/DensityOne.lean#L105) bounds the number of exceptions through $N$ by $N^\varepsilon$ for each fixed $\varepsilon>0$ and all sufficiently large $N$.

## The finite interpolation estimate

Fix an integer $s\ge16$. Let $S$ contain at most $s$ pairs $(k,m)$ of nonnegative integers below $s$. Require that $(k,m+1)\in S$ implies $(k,m)\in S$. For real $a_{km}$ write

$$
 F(x)=\sum_{(k,m)\in S}a_{km}x^m e^{-(2k+3)x}.
$$

If $|F|\le E$ at $|S|^2$ points in $[0,s]$ with mutual distances at least $1/s$, then

$$
 \max_{j\in S}|a_j|\le E\,\exp(s^5/2)
$$

for nonempty $S$. The [interpolation theorem](../OZDI_asym/OZDI_asym/DensityOne/JetInterpolation.lean) also covers the empty family by quantifying over its members.

Choose a label $(k_*,m_*)$ of maximal order, put $\lambda_k=2k+3$ and differentiate $e^{\lambda_{k_*}x}F(x)$. After removing that exponential, the new coefficients are

$$
 b_{km}=(\lambda_{k_*}-\lambda_k)a_{km}+(m+1)a_{k,m+1},
$$

where an absent successor contributes zero. The chosen label disappears and the remaining set is again closed under lowering the order.

The [sampling step](../OZDI_asym/OZDI_asym/DensityOne/SampleStep.lean) keeps either $m$ exact zeros or $m^2$ separated small values when going from $m+1$ to $m$ labels. For exact zeros, Rolle gives the next set without any spacing requirement. For small values, each adjacent gap contributes a derivative zero or a controlled derivative sample. In the latter case the function is injective on the gap by Rolle, hence monotone. The mean value theorem on the interval trimmed by $d/4$ at both ends bounds the derivative by four times the endpoint error divided by the current spacing $d$. These samples are at least $d/4$ apart. If fewer than $m$ gaps give zeros, at least $m^2$ controlled samples remain.

Put $B=\exp(4s^2)$. The inequality $4^s\le B/s$ reserves the loss of spacing for every step. On $[0,s]$, both the increasing exponential and the absolute value of each atom are bounded by $B$. Each step therefore costs at most $B^2$ for the samples. [Coefficient recovery](../OZDI_asym/OZDI_asym/DensityOne/JetRecover.lean) costs at most $B^{s+5}$ by descending in the order at the other rates, using the successor term at the chosen rate and using one original value to recover $a_{k_*,0}$. The final estimate follows from $B^{(s+7)s}\le\exp(s^5/2)$.

## From prime samples to the full polynomial

Write $s=\lfloor i^{1/16}\rfloor$, $t=d_{2^{i+1}}$, $q=(t+2)^6$ and $U=2^i/s^6$. On late shells $q^{t+1}\le s$. [Chebyshev's bound](../OZDI_asym/OZDI_asym/DensityOne/SeparatedPrimes.lean) supplies at least $(t+1)^4$ distinct primes $p\le q$. Their logarithms are separated by at least $1/s$. The real estimate applied to the two parts of a complex row, with the sign $(-1)^m$ absorbed into each coefficient, gives the linear prime estimate with loss $C=\exp(s^5)$.

Take $P$ over the grid $0\le k,m\le t$. Let $c_P(n)$ be the Dirichlet coefficient of $P$ and $f_j(n)$ that of the jet labelled $j$. For $n\ge1$ and a prime $p$, let $v_p$ denote the exponent of $p$ in a positive integer. The prime derivative gives

$$
 v_p(pn)c_P(pn)
 =\sum_j\sum_{d\mid n}c_{\partial_jP}(d)\,v_p(pn/d) f_j(pn/d).
$$

The term $d=n$ is the linear prime row. Every other term uses a smaller index. [Induction on the index and then on degree](../OZDI_asym/OZDI_asym/DensityOne/QuantDescent.lean) bounds every ordinary coefficient of a polynomial of degree at most $t$ by

$$
 \left(\max_{1\le n\le q^t}|c_P(n)|\right)
 \left(C^{8s+1}\right)^{t+1}.
$$

The [shell estimates](../OZDI_asym/OZDI_asym/DensityOne/QuantScale.lean) bound the loss by $\exp(U)$. A row with at least one coefficient of modulus one therefore has some Dirichlet coefficient of modulus at least $\exp(-U)$ among the first $s$ terms. This supplies [Detect](../OZDI_asym/OZDI_asym/DensityOne/Assemble.lean). The alternative sufficient condition via a [square prime minor](../OZDI_asym/OZDI_asym/DensityOne/PrimeDetection.lean) is unused in this proof.

## The two estimates in the density argument

The [main proof](../OZDI_asym/OZDI_asym/DensityOne.lean#L189) supplies the same coefficient estimate by [prime interpolation](../OZDI_asym/OZDI_asym/DensityOne/PrimeInverse.lean#L91) and [coefficient descent](../OZDI_asym/OZDI_asym/DensityOne/Detection.lean#L57). Either argument gives the input for the following two steps.

**Offset rows.** Set $R=2^i$, $T=\lfloor R/s^6\rfloor$. For any $s^s$ distinct offsets in $[0,T]$ from a common block start within this shell, with admissible polynomials, write $a_j$ for their monomial rows and $u_j$ for the offsets. The [integral row theorem](../OZDI_asym/OZDI_asym/DensityOne/IntegralRows.lean#L11) provides a common row $w$ with at least one entry of modulus one. For each $n<s$ it gives weights satisfying

$
 \sum_j z_{nj} x_\ell^{u_j}a_j=\mathbf{1}_{\ell=n}w
 \quad(0\le \ell\le n),\qquad
 \sum_j |z_{nj}|\le\exp(Us^4),
$

where $x_\ell=(\ell+1)^{-2}$. The common row lets us choose the detected coefficient *after* constructing the weights. [Assembly](../OZDI_asym/OZDI_asym/DensityOne/Assemble.lean#L114) combines the coefficient, mass, height and weight estimates. Hence each block of length $T+1$ has at most $s^s-1$ failing shifts.

**Logarithmic cost.** With $D_i=s^6$ and $K_i=m_i=s$, the [cost estimate](../OZDI_asym/OZDI_asym/DensityOne/Envelope.lean#L32) follows from $s^{16}\le i$ and $s\to\infty$. Explicitly,

$
 0\le \frac{\log D_i+m_i\log K_i}{i}
 =\frac{(s+6)\log s}{i}\le \frac{7s^2}{i}\le\frac{7}{s^{14}}
$

on late shells. The [block count](../OZDI_asym/OZDI_asym/DensityOne/Cost.lean#L11) is at most $s^6$, including the rounding allowance.

### An explicit prefix bound on paper

Let $B(N)$ count all shifts through $N$ failing the margin, and put $J=\lfloor\log_2 N\rfloor$, $S=\lfloor J^{1/16}\rfloor$. For a constant $C_0$ covering the finitely many early shells, the preceding block count gives

$
 B(N)\le C_0+\sum_{i=i_0}^{J}s_i^6(s_i^{s_i}-1)
 \le C_0+(J+1)S^{S+6},\qquad s_i=\lfloor i^{1/16}\rfloor.
$

Indeed $s_i\le S$ and the last shell can be counted in full. Since $\log S\le (\log J)/16$ and $S\le J^{1/16}$,

$
 \log(1+B(N))\le \tfrac1{16}J^{1/16}\log J+O(\log J).
$

This is a paper consequence of the shell estimates. The Lean endpoint states the [subpower bound](../OZDI_asym/OZDI_asym/DensityOne/Rate.lean#L21) and density limit.

## Scope

A shift with several failing tests contributes just once to $B(N)$. The uniform-interval and height-free implications have separate inputs. No conclusion of numerical algebraic independence at a particular shift follows.

For $M_{\rm box}(N)$ counting shifts through $N$ admitting any **exact** relation within those limits, every counted shift fails the margin. Consequently

$$
 \forall\varepsilon>0,\quad M_{\rm box}(N)\le N^\varepsilon\quad\text{eventually},\qquad
 \forall\delta>0,\quad M_{\rm box}(N)<\delta N\quad\text{eventually}.
$$

Every nonzero integer relation of the allowed degree and labels on a good shift $r\ge 3$ has height strictly greater than $\exp(r/\log r)$. These quantifiers do not bound $M_I(N)$ for unrestricted relations.

## Native work checks

All checks below used Lean 4.33.0 on `leaner-e-02`. Each source link is pinned to the revision in its own receipt. The request column links to the private scheduler.

| Endpoint | Request by source revision | Native build receipt |
|---|---|---|
| [Conditional prime-control implication](https://github.com/randogelist/attack-on-stokes/blob/4c7f76cf5549e242862a3c645a3860ad344299bf/OZDI_asym/OZDI_asym/DensityOne/PrimeDetection.lean) | [4c7f76cf55](https://github.com/randogelist/test/blob/f9fd8216161d068962d6f8a0f9d7a758b0357054/requests/ozdi-density-one-prime-4c7f76cf55-e02.json) | [155623572338](https://github.com/randogelist/test/actions/runs/50436869084/job/155623572338) |
| [Main unconditional theorem](https://github.com/randogelist/attack-on-stokes/blob/3e646b344a9b9357acf03839dfbaa317d16d7cf0/OZDI_asym/OZDI_asym/DensityOne.lean) | [3e646b344a](https://github.com/randogelist/test/blob/e998c32d75b0f64ad7e31857e432fc5683207991/requests/ozdi-density-one-3e646b344a-e02.json) | [155625504895](https://github.com/randogelist/test/actions/runs/50437463500/job/155625504895) |
| [Unconditional proof by separated samples](https://github.com/randogelist/attack-on-stokes/blob/95d9b8d2bd6bfe4ffc5a230b0e3abf5b3a36a154/OZDI_asym/OZDI_asym/DensityOne/SeparatedDensity.lean) | [95d9b8d2bd](https://github.com/randogelist/test/blob/e3472587432ee3c7d4968423b163aa05353a45df/requests/ozdi-density-one-separated-95d9b8d2bd-e02.json) | [155627165110](https://github.com/randogelist/test/actions/runs/50437960155/job/155627165110) |

Both unconditional endpoints report only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`. The builds finished with exit code 0. Final certification, database admission and binary publication are separate steps. The [register](OZDI_Density_One_B-TIER.txt) includes the earlier failed build of the sampling lemma.
