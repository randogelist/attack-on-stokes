# GP–4D prime exceedance and RH

**GP_4D_RH_Equivalence · 20 December 2026 · Prelean source**

The main root states the weighted exceedance limit and its equivalence with Mathlib's classical Riemann hypothesis. It includes a proof attempt for each direction without an extra analytic hypothesis. No proof of the vanishing estimate is supplied. This packet makes no claim to a proof of RH.

## Integration

| Item | Binding |
|---|---|
| Source base | randogelist/attack-on-stokes, main snapshot 1c67c2046a15cf4673755753193cfbd180f628b7 |
| Package | LeanCutout/CompilePackets/AHVRPNT |
| Toolchain | leanprover/lean4:v4.33.0 |
| Existing import | AHVRPNTChecks.GP4D.main |
| Main check target | +AHVRPNTChecks.GPExceedance.main:leanArts |
| Separate conditional check | +AHVRPNTChecks.GPExceedance.Spine.SecondMoment:leanArts |
| Namespace | AHVR.PrimeReconstruction.GPExceedance |

This directory extends the existing AHVRPNTChecks library. The repository supplies GP4D and NativeMathlib433. The main and second-moment checks are independently addressable.

## Exact statistic

The source index is $k\ge0$. The paper order is $r=k+1$. Put $X=10^r$ and $s_t=2+it$. The definition of discrepancy uses the prime-supported Dirichlet coefficient and a finite antiderivative. The lemma discrepancy_eq identifies the literal expression

$$
P_r(t)=\frac{1}{k!}\left(
\sum_{p\le X}\frac{(\log p)^{k+1}}{p^{s_t}}-
\int_1^X \frac{(\log x)^k}{x^{s_t}}\,dx\right).
$$

For $d\mu(t)=2\,dt/[\pi(4+t^2)]$ the Lean function L at k is

$$
L_r=\mu\{t:(2/3)^r<|P_r(t)|\}.
$$

## Main statements

For a distinct nontrivial zero $\rho=\beta+i\gamma$ with $\beta>1/2$, set $d_\rho=\sqrt{9/4-(2-\beta)^2}$. The set shadow is the union $U$ of the intervals $(\gamma-d_\rho,\gamma+d_\rho)$. Overlaps count once.

| Declaration | Statement |
|---|---|
| GP_EXCEEDANCE_LIMIT | $L_r\to\mu(U)$ |
| GP_EXCEEDANCE_INTERVALS | The same limit with the intervals written out |
| GP_EXCEEDANCE_RH_IFF | $\mathrm{RH}\iff L_r\to0$ |
| GP_EXCEEDANCE_SUBSEQ_IFF | $\mathrm{RH}\iff$ there exists a strictly increasing subsequence with limit zero |
| RH_of_prime_exceedance | The explicit hypothesis PrimeExceedanceVanishes implies RH |

The final implication has an open arithmetic premise. A future native pass of the equivalence alone would leave this premise unresolved. Simplicity is not assumed. The stronger conjecture about $3\xi'(5/2)/\xi(5/2)$ is outside these declarations.

## Proof structure

1. Base fixes the finite prime transform, continuous term, strict exceedance set, weight and zeros. Antiderivative derives the integral from a finite exponential polynomial by differentiation and the fundamental theorem of calculus.
2. PrimeTail and IntegralTail remove the cutoffs. The prime tail uses the summable majorant $\tfrac32\log n/n^{51/50}$ following from $3^{25}\le 10^{12}$. The scaled integral tail is bounded by $(3/\sqrt{10})^r$.
3. Higher splits the Mangoldt series into primes, all even exponents, and odd powers at least three. The last row is analytic for $\Re s>1/3$. Poles uses the entire regularization of $(s-1)\zeta(s)$ and extracts the logarithmic principal part at a zero of arbitrary multiplicity.
4. Coefficients and Germ compare the finite transform to the signed Taylor coefficients of the negative logarithmic derivative of the regularization. At $t\ne0$, the correction from even powers is analytic on a neighborhood of the closed radius-$3/2$ disk. Its doubled argument lies in $\Re s\ge1$ and misses the pole at one. Readout also identifies the coefficients via the existing four-dimensional Laplacian.
5. Geometry excludes distance ties and boundary heights up to a null set. Transfer shows that the scaled transform tends to zero off the union, and that at a unique nearest zero $(s_t-\rho)^r P_r(t)\to-m_\rho$. The latter forces strict exceedance. Measure passes to the limit by dominated convergence. Positivity on nonempty open sets and reflection of zeros give the RH equivalence.

## Separate second-moment route

The file Spine/SecondMoment.lean has its own check target. The main root does not import it. It defines
$W_k=2\cdot4^k(k!)^2/(2k)!$, the scaled energies
$G_k^*=(3/2)^{2r}G_r$, $Q_k^*=(3/2)^{2r}Q_r$, and $Y_r=W_k(G_k^*-Q_k^*)$.
It supplies the inequalities $L_r\le G_k^*$ and $k+1\le W_k^2$.

The proposition BoundedYOften means that a fixed finite upper bound holds at arbitrarily large orders. Two global estimates are left as named hypotheses in GP_Y_BOUNDED_IFF.

| Hypothesis | Needed for |
|---|---|
| HigherPowerBound, $\sup_k W_k Q_k^*<\infty$ | BoundedYOften implies RH |
| CriticalMomentBound, $\mathrm{RH}\Rightarrow\sup_k W_k G_k^*<\infty$ | RH implies BoundedYOften |

The first direction uses the existence of the exceedance limit. If this limit were positive, $W_k L_r$ would diverge, contradicting the two upper bounds along the selected orders. The reverse direction uses nonnegativity of the higher-power energy.

## Evidence

Static source inspection only. The imports and module graph were reviewed separately from the mathematical arguments. Native results are tracked separately for each source revision and check target. Existing GP4D evidence is limited to the earlier source.
