# Odd values from high orders alone

[Earlier rank structure](OZDI_ANCHOR_STRUCTURE.md) · [Sparse tests](URH_SPARSE_ANCHORS.md) · [Family definitions](URH_ODD_SAMPLE_BRIDGE.md) · [Reciprocal growth on paper](URH_ODD_ROW_RIGIDITY.md)

**What is now unconditional.** Among nonnegative sequences, the odd half-scale rows at all sufficiently high orders, together with a bound on the alternating binomial differences of the direct samples, determine every value beginning with $\zeta(5)$. There is precisely one free entry. Decay of the same differences recovers $\zeta(3)$ too. No arithmetic anchor, infinite-rank assumption, RH assumption or reciprocal cancellation enters this result.

As a result, a proposed rational value at a fixed site can be excluded by a finite list of rational linear inequalities whenever it is false. The outstanding quantifier is **every proposed rational at that site**. For the zero questions the outstanding input is **subpower cancellation**, with the additional analytic family assumptions in Section 4.

## 1. The exact ambiguity

Write $x_j=\zeta(2j+3)-1$, $u_j(y)=1+y_j$ and

$$
 \Delta_s u=\sum_{j=0}^s(-1)^j\binom{s}{j}u_j,\qquad
 A_{mj}=\binom{2j+2}{2m+1}4^{-j-1},\qquad h_m=3^{-2m-2}.
$$

Assume $y_j\ge0$. Row $m$ is the equation $\sum_{j\ge0} A_{mj}y_j=h_m$ with convergence. In the table, a tail means every $m\ge K$ for some finite $K$. An arbitrary infinite subset of orders is a different condition.

| Rows used | Condition on $\Delta_s u(y)$ | Lean conclusion |
|---|---|---|
| All | Bounded | [$y=x$](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHHalfBound.lean) |
| A tail | Bounded | [Exactly $y_0\ge0$ arbitrary and $y_j=x_j$ for $j>0$](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBoundedTail.lean) |
| A tail | Tends to zero | [Exactly $y=x$](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailSamples.lean) |

The middle line describes the union over possible starting orders. For any fixed $K\ge1$ it also gives the exact answer since $A_{m0}=0$ for $m\ge1$. The last condition holds at $x$ by the existing [positive majorant](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMajorant.lean) and [bound](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBaseline.lean)

$$
 0<B_s=|\Delta_s u(x)|\le 2/(s+1).
$$

This proof uses **direct** differences. The earlier threshold result for differences of **reciprocals** remains a separate paper argument.

### Proof structure

1. **Subtract the true rows.** For $j\ge K$, the diagonal term alone bounds $y_j\le1$. The remaining entries are finite in number. For $d=y-x$, first suppose all homogeneous rows vanish. The [reflection lemma](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHReflection.lean) gives $D(t)=D(1-t)$ near $1/2$ for $D(t)=\sum d_j t^{2j+2}$. Evenness gives $D(t)=D(t-1)$ there.
2. **Continue using direct differences.** [Binomial inversion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHGenerating.lean) identifies the germ with
   $$
   F(t)=v\sum_{s\ge0}\Delta_s d\,(-v)^s,\qquad v=\frac{t^2}{1-t^2}.
   $$
   On $|\Re t|<3/5$ one has $|1-t^2|-|t^2|\ge1/16$. The [strip estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHStrip.lean) gives analyticity and $|F(t)|\le16 C|t|^2$ when $|\Delta_s d|\le C$.
3. **Use the overlap.** The identity theorem extends the equality across the overlap with the strip shifted by one. [Translation by a nearest integer](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPeriodize.lean) produces an entire periodic function of polynomial growth. [Cauchy's estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPeriodicGrowth.lean) reduces the degree under differentiation. Induction and periodicity make the function constant, and its value at zero is zero. [Uniqueness of coefficients](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHRigidity.lean) gives $d=0$.
4. **Discard any finite prefix.** [Repair the missing rows](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailFill.lean) in descending order by subtracting a sequence $a$ supported below $K$. Each repair uses a nonzero diagonal entry and leaves later rows unchanged. Apply the same reflection to $d-a$ and continue it as $F(t)-\sum_{j<K}a_jt^{2j+2}$. The [polynomial correction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailPolynomial.lean) preserves polynomial growth. This [forces $d=a$](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailRigidity.lean) even though $\Delta a$ need not be bounded at the start of the argument.
5. **Determine the finite remainder.** Shifting $d$ by one takes a first difference of $\Delta d$. Induction reduces finite support to the observation that a bounded sequence cannot have constant nonzero first difference. Thus only $d_0$ survives. It adds a constant to every binomial difference, which [decay removes](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTailDelta.lean).

## 2. Finite inequalities and the arithmetic frontier

For $N\ge K$, the [panel](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFinitePanel.lean) $P_{K,N}$ uses $0\le y_j\le1$ for $j<N$ and the following two lists of rational linear inequalities. All binomial differences here are real.

$$
\begin{aligned}
 |\Delta_s u(y)|&\le \frac2{s+1} &&(K\le s<N),\\
 \left|\sum_{j<r} A_{mj}y_j-h_m\right|
 &\le \frac{16}{7}2^{2m+1}(9/16)^{r+1}
 &&(K\le m<N,\ 0\le r\le N).
\end{aligned}
$$

The [remainder bound](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHRowBounds.lean) follows by bounding a single term in $(1+1/2)^{2j+2}$ and summing a geometric series. The true sequence lies in every panel. In the compact cube of sequences the panels are closed and nested as $N$ increases with $K$ fixed. Their intersection is the singleton $x$ by Section 1. Thus every open neighborhood of $x$ contains an entire panel. This is `panel_open`. The cube outside the first $N$ positions is immaterial by `Panel.truncate`.

The [finite exclusion theorem](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteUniversal.lean) gives the following exact formulation for **each** fixed $k$.

$$
 \boxed{
 Z_k\notin\mathbb Q
 \iff
 \forall q\in\mathbb Q\ \exists N>k:\quad
 P_{k+1,N}\ \cap\ \{y:1+y_k=q\}=\varnothing .
 }
$$

Here $Z_k=\zeta(2k+3)$. The half rows only see entries above $k$. The higher differences see the low unknowns as well. This distinction is essential. No individual odd value is supplied to the panel. The proof gives no bound on $N$ in terms of $q$.

[`panel_finite_ne_iff` and `panel_free_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteRank.lean) also handle any finite list of proposed relations at once and give a criterion for $\mathbb Q$-independence of $1,Z_k,Z_n$. Each nontrivial rational form may require a different depth. [`common_half_rows`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHHalfBridge.lean) applies the existing common omission schedule under `CX_BR`. The same omitted site works for the rank tests of all $k\le M^2$ and the ordinary analytic test at $M$. The forward implication from a successful rank test to irrationality uses no `CX_BR`.

### A dual target on paper

The following two deductions have not been formalized in Lean. They identify what an arithmetic proof using these finite inequalities would need to do.

Fix $q,k,N$ and encode the two lists above together with both inequalities for $1+y_k=q$ as $Ay\le b$, keeping the unit box separate. A sufficient and necessary certificate for exclusion is a **nonnegative rational** row multiplier $\lambda$ with

$$
 \sum_{j<N}\min(0,(\lambda^T A)_j)>\lambda^T b. \tag{1}
$$

Indeed the left side is the minimum over the box. Conversely, if the system is infeasible, the closed convex set $D=\{Ay-b:y\in[0,1]^N\}+\mathbb R_{\ge0}^{\,p}$, with $p$ inequalities, omits zero. It is closed since the first summand is compact. Its nearest point $v$ to zero exists by minimizing on a sufficiently large closed ball. Differentiating along segments gives $v\cdot z\ge\|v\|^2>0$ for all $z\in D$. The positive coordinate rays show $v\ge0$. This gives (1) with $v$ and strictness permits a nearby nonnegative rational multiplier. Hence a structured family of multipliers indexed by the candidate $q$ would suffice. Compactness alone provides no such family for every $q$.

### Why uniform depth is impossible

For $s\ge1$ the first node in the [telescoping argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHTelescope.lean) contributes zero. At an integer $w\ge2$,
$$
 w^{-3}\le w^{-2}-(w+1)^{-2}
$$
by $w^2-w-1\ge0$. Applying the same power-increment inequality and telescoping gives $B_s\le1/(s+1)$ for $s\ge1$. Consequently for $N>k$ the projection of $P_{k+1,N}$ onto $y_k$ contains the interval about $x_k$ of radius
$$
 \rho_{k,N}=\min\left(x_k,1-x_k,\ \frac{1}{N\binom{N-1}{k}}\right).
$$
Indeed, vary only $y_k$. Higher half rows are unchanged. For $k<s<N$, its effect on the difference is at most $\binom{s}{k}\rho_{k,N}\le1/(s+1)$. The interval has positive length since the Dirichlet series and diagonal bound give $0<x_k<1$. Every fixed depth therefore admits some rational coordinate. This explains the order of quantifiers above and puts a lower bound on the depth required for a close rational candidate.

## 3. Ordinary RH using the same finite constraints

For a fixed $M$, put

$$
 E_M(y)=\sum_{s<M}(s+1)^{3/2}
 \left|\Delta_s\left(j\mapsto(1+y_j)^{-1}\right)\right|^2.
$$

[`guaranteed_iff` and `guaranteed_fin_iff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteEnergy.lean) prove that $E_M(x)<w$ if and only if there is some $N\ge M$ for which $E_M(y)<w$ for **every** $y\in P_{K,N}$. The cutoff $K$ may be taken to be $M$. The strict inequality gives an open neighborhood at $x$. Here the nonlinear energy test is applied to a set defined by rational linear inequalities.

In [`FrequentTest`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFrequency.lean), for every $\varepsilon>0$ one may choose an integer $d>0$ and $C\ge0$. The cutoffs $M$ passing with allowance $w=C M^{\varepsilon/d}$ must have lower logarithmic density strictly greater than $1/d$. Applying this to the preceding test with $K=M$ implies ordinary RH by [`rh_of_high_panels`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteUniversal.lean). Existence of the required dense sets of successful cutoffs remains open.

## 4. The fixed universal family

For a numerator sequence $c$, define

$$
 b_s(y)=\max\left(\frac1{6(s+1)},|\Delta_s u(y)|\right),\qquad
 W_M(c,y)=\sum_{s<M}\frac{(|c_s|/b_s(y))^2}{\sqrt{s+1}} .
$$

The [lower bound](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProfile.lean) makes $b_s(x)=B_s$. The maximum keeps the denominator positive throughout the trial cube. [`UniformTest c M w`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteUniversal.lean) asks for $N\ge M$ such that $W_M(c,y)<w$ for all $y\in P_{M,N}$. By `uniformTest_iff` this is exactly $W_M(c,x)<w$. In particular the normalization below order $M$ can be forced by constraints at orders $M$ and above.

The [mixed test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHRowTest.lean) instead uses a solution of a tail of half rows and bounded direct differences. Its normalizer is recovered by the earlier [omitted-site reconstruction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHReconstruction.lean). At each cutoff it may use either the whole prefix through $M^2-1$ or, under `SmoothMoments`, one sample from each square interval. The two options can vary across cutoffs. The [quadrature estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHQuadrature.lean) controls the total error by a harmonic sum. [`uniform_iff_rows`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteUniversal.lean) proves equivalence after applying `FrequentTest`. Both tests are then equivalent to `Cancellation c`. The strict and weak bounds are interchangeable at this stage because the constant can be increased.

The [applications](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteUniversal.lean) have different remaining hypotheses.

* **Primitive Dirichlet GRH.** Apply `primitive_grh_of_panels` with $c_s=\Delta_s(j\mapsto1/L(3+2j,\chi))$ for each primitive character. The remaining estimate is the frequent test for each such sequence.
* **Fixed universal predicate.** Apply `universal_of_panels` with $c_s=\Delta_s(j\mapsto1/F_a(3+2j))$. Besides the frequent tests, one needs inverse series, nonvanishing for $\Re s>1$, differentiability for $\Re s>1/2$ away from 1, and a reflected zero cover. Each marked zero $s$ must be a zero of a realized function and have a partner zero $t$ with $\Re t=1-\Re s$, with both points distinct from 1. This gives the [unfolded family conclusion](URH_ODD_SAMPLE_BRIDGE.md). The panel supplies the normalizer. The functions, numerator sequences and zero cover remain family inputs.

## 5. Native Lean checks

* [The half-row bridge](https://github.com/randogelist/attack-on-stokes/commit/e913c48ec69249e1e80e22736ddc3dee47741054) passed [Worker 1](https://github.com/randogelist/test/actions/runs/50529990411/job/155914198073).
* [The mixed family test](https://github.com/randogelist/attack-on-stokes/commit/c89007fe39e90f0251032aa7d75b4c98673aee6f) passed [Worker 1](https://github.com/randogelist/test/actions/runs/50530202006/job/155914818317).
* [The compactness and energy transfer](https://github.com/randogelist/attack-on-stokes/commit/560be83b77fddb745bf06fb86be9b2bd790eb2bd) passed [Worker 1](https://github.com/randogelist/test/actions/runs/50530536149/job/155915876958).
* [The combined source at 03bf649f0877](https://github.com/randogelist/attack-on-stokes/commit/03bf649f087741aadc4bce109734a7a65c40f0dc) passed the [Worker 1 native build](https://github.com/randogelist/test/actions/runs/50530739295/job/155916499748) under [this immutable request](https://github.com/randogelist/test/blob/42fdfc16871d7071204b4d0d7ee6f8e0a3634e78/requests/dai-anchors-rigseven-03bf649f08-e01.json). The final target `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFiniteUniversal:leanArts` reaches all 58 URH modules in this series. The 15 declarations printed there depend only on `propext`, `Classical.choice` and `Quot.sound`. All mathematical hypotheses remain in force. The check covers native work only. Final certification and database admission are separate.
