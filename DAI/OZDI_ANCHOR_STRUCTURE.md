# Fixed odd zeta values and the two binomial systems

Write $Z_j=\zeta(2j+3)$ and $x_j=Z_j-1$ for $j\ge0$. Fix $k$ **before** choosing the auxiliary indices. Our target is $Z_k\notin\mathbb Q$.

**Both families of odd-order binomial identities allow positive sequences** arbitrarily close to $x$ with a rational value at $k$, transcendental values everywhere else and, under `CX_BR`, infinite rational rank. Adding the even equation at every sufficiently large index determines the entire sequence. In fact one odd scale then suffices. The arithmetic question is whether this uniquely selected sequence can have a rational coordinate.

These are results about the project's internal approach. The proofs below do not assume Hoffman independence. The [separate upstream route](OZDI_LOGARITHMIC_DENSITY_HOFFMAN.md) and the [positive-order jet problem](README.md) have different hypotheses and goals.

## What to apply

| Question | Lean declaration | What is gained |
|---|---|---|
| Can two prescribed late omissions test every earlier target? | [`fixed_iff_two_omissions`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/OmittedAnchors.lean) | Under `CX_BR`, one increasing schedule and one cutoff work for every $k$. A single successful rank test suffices unconditionally. |
| Can good density sites be used without assuming they contain $k$? | [`fixed_iff_power_logLower_half_local`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/PowerDensity.lean) | With the local projection and frequency hypotheses, success using $Z_n$ or $Z_n^2$ has lower logarithmic density at least $\rho/2$ exactly when $Z_k$ is irrational. |
| Can an exceptional relation be detected at a single integer? | [`infinite_local_atomTwo_rank`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/OneAtom.lean) | Under `CX_BR`, one affine relation forces infinite rational response rank at integer 2, even in an arbitrarily small neighborhood of its coefficient. |
| Can fixed-site rational approximation errors give the transverse trace? | [`iterate_not_trace`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorIteration.lean) | No choice of stages can make these errors equal such a trace eventually. |
| Which identities distinguish the actual zeta sequence? | [`rational_site_models`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorFrontier.lean) and [`unit_eventual_unique`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/TailRigidity.lean) | The odd identities allow a rational site. Every altered model fails the even equation arbitrarily far out. |

All new declarations are in `Secondgen.Admission.Anchored`. The entry point is [`AnchorFrontier.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorFrontier.lean).

## 1. Two sums that omit both indices

For $t\in\{1/2,1\}$, put

$$
 b_j(t)=\binom{2j+2}{2k+1}t^{2j+2},\qquad
 R_{1/2}=3^{-2k-2},\qquad R_1=(1+2^{-2k-2})/2.
$$

The [odd rows](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorRows.lean) give $\sum_{j\ge0} b_j(t)x_j=R_t$. The proof expands the [even part of the geometric binomial series](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/EvenRows.lean) at each denominator, then uses nonnegative real summation and telescoping. The first $k$ terms vanish. For $n>k$, define

$$
 T_t=\sum_{\substack{j>k\\j\ne n}} b_j(t)x_j,\qquad
 r_t=\frac{b_n(t)}{b_k(t)},\qquad
 U_t=1+r_t+\frac{R_t-T_t}{b_k(t)} .
$$

[`omit_sum` and `recover_mix`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/OmittedAnchors.lean) prove convergence and $U_t=Z_k+r_tZ_n$. The slopes differ because $r_{1/2}=4^{k-n}r_1$ and $r_1>0$. Thus $1,U_{1/2},U_1$ are rationally independent exactly when $1,Z_k,Z_n$ are. This uses finite linear algebra after taking the sums. It requires no closure of rational spans under limits.

Write $S(k,n)$ for this independence of $1,U_{1/2},U_1$. [`outside_of_tailTest`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/OmittedAnchors.lean) proves $S(k,n)\Rightarrow Z_k\notin\mathbb Q$ without a rank hypothesis. The [trace schedule theorem](../secondgen/PreLean/Spine/Admission/PAHVRBRSummable.lean#L27) supplies a schedule from `CX_BR`. The new [common cutoff](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UniversalAnchors.lean) gives

$$
 \exists\sigma,L\quad\forall k,i,j,\qquad
 L\le i<j,\ k<\sigma(i)
 \quad\Longrightarrow\quad
 \big[ Z_k\notin\mathbb Q\ \Longleftrightarrow\
 S(k,\sigma(i))\lor S(k,\sigma(j))\big].
$$

Why does this work? Beyond the cutoff, any two distinct auxiliaries are independent together with 1. If $Z_k$ is irrational, at most one auxiliary can lie in the two-dimensional span of $1,Z_k$. The schedule can be sparse in the original indices.

**At $\zeta(5)$.** With $k=1,n=2$, both inputs start at $\zeta(9)$. The identities give

$$
 64T_{1/2}-T_1=64/81-17/32-12(\zeta(5)-1).
$$

This paper specialization illustrates the information in the two rows. Proving rank three for this particular omission would establish independence with $\zeta(7)$ as well. The schedule removes the need to specify this omission.

## 2. Why rank and density leave a gap

For each $k$ and $\varepsilon>0$, [`rational_site_models`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorFrontier.lean) constructs a real sequence $y$ with all the following properties.

* For every $j$, $y_j>0$ and $|y_j-x_j|<\varepsilon x_j$.
* Both odd-row totals are exactly the same for every row index.
* $1+y_k$ is rational and every $1+y_j$ for $j\ne k$ is transcendental over $\mathbb Q$.
* If `CX_BR` holds for the original values, then the $y_j$ have infinite rational rank.
* The even equation fails at arbitrarily large indices.

Here is the [construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/FlexibleRows.lean). Write

$$
 w_j(u)=\frac{(-1)^{j+1}u^{2j+2}}{(2j+2)!},\qquad
 v_j=w_j(4\pi)-2^{2k+2}w_j(2\pi).
$$

[The odd transform](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/SineRows.lean) of $w(u)$ in row $m$ equals $(-1)^{m+1}(ut)^{2m+1}\sin(ut)/(2m+1)!$. It vanishes at both scales for both frequencies. Also $v_k=0$ and $v_j\ne0$ elsewhere. Choose $c$ small so that $x_k+c w_k(2\pi)$ is rational and strictly greater than $x_k$. Vary $s$ in

$$
 y_j=x_j+c w_j(2\pi)+s v_j.
$$

[A uniform bound](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/WaveBound.lean) controls every coordinate at once. Each off-target site excludes only countably many parameters for transcendence. At most one further parameter can destroy infinite rank. Indeed, two finite-rank choices would give finite rank for $v$ by subtraction and scaling. Off $k$, each $w_j(2\pi)$ is a rational multiple of $v_j$. Adding one coordinate preserves finite rank, so the original sequence would also have finite rank. [`rank_stability_subsingleton`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/RankStability.lean) formalizes this argument.

These are comparison sequences. They need not arise from a Dirichlet series, satisfy the underlying KING estimates, or carry the full structure of the project jets. The conclusion concerns precisely the two odd identities, positivity, relative accuracy, infinite rational rank and the set of transcendental sites.

## 3. What the even equation restores

For a sequence $y$ put

$$
 (Dy)_k=\sum_{j\ge0}\binom{2j+2}{2k+2}2^{-2j-2}y_j,\qquad
 (Py)_k=\frac{(Dy)_k+2^{-2k-2}y_k}{2},\qquad
 r_k=2^{-2k-3}+\tfrac12\,3^{-2k-3}.
$$

[`centered_fixed`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorRows.lean) gives $x=r+Px$. The [row mass](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/RowContraction.lean) of $P$ is $(1+3^{-2k-3}+2^{-2k-2})/2\le139/216$. The operator sees only $j\ge k$. Consequently a bounded difference between solutions on a tail is zero on that tail.

There is a stronger reconstruction statement. Assume just the $t=1$ odd identities at every index and $y_j=r_j+(Py)_j$ for all sufficiently large $j$. The row $m=0$ forces $(2j+2)y_j\to0$, hence $y$ is bounded. The even equation now identifies the tail. Each preceding odd row has nonzero diagonal $2j+2$, so [descending one index at a time](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/TailRigidity.lean) identifies the rest. No rank or density input occurs here.

[`fixed_iff_no_rational_model`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/TailRigidity.lean) leaves a precise arithmetic problem expressed using only rational coefficients. For a prescribed $k$, exclude a real solution of these unit-scale odd equations and eventual even equations with $1+y_k\in\mathbb Q$. Uniqueness alone supplies no exclusion.

### Iteration and the BR obstruction

Let $A_0=0$ and $A_{N+1}=r+PA_N$. For $g_\ell(k)=\ell^{-2k-3}$ and $\ell\ge2$,

$$
 Pg_\ell=g_{2\ell}+\tfrac12(g_{2\ell-1}+g_{2\ell+1}).
$$

[`iterateRow_rational` and `iterateRow_error`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/IteratedRows.lean) show that every $A_N(k)$ is rational and

$$
 |x_k-A_N(k)|\le (139/216)^N x_0 .
$$

At a fixed site all errors lie in $\operatorname{span}_{\mathbb Q}(1,x_k)$. A transverse relation on a BR schedule produces traces which eventually leave the span of their predecessors. More precisely, [`trace_budget`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/TraceBlocks.lean) bounds the number of returns to the preceding span plus $W$ in any sufficiently late block by $\dim_{\mathbb Q}W$, even when the finite-dimensional $W$ is chosen after seeing the block. Each assisted return increases the dimension of the intersection of $W$ with the observed span. Thus [`iterate_not_trace`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorIteration.lean) applies even when the stages vary arbitrarily. This obstruction is specific to identifying the scalar errors with the trace.

## 4. Where an arithmetic input would finish the argument

**The first Mangoldt coefficient.** For $p=X_{k,0}-q$, the first nonzero coefficient occurs at integer 2 and is $\log(2)/(8\cdot4^k)$. On an actual relation, multiplying $p$ by $X_{j,0}$ multiplies this coefficient by $Z_j$. Under `CX_BR`, one such relation therefore produces infinite rank, even with arbitrarily late multipliers and coefficients arbitrarily close to the first one. [`all_outsideQ_iff_finite_atomTwo_rank`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/OneAtom.lean) reduces all sites to a finite-dimensional upper bound for these products **restricted to actual affine relations**, at any one fixed multiplier cutoff. The upper bound is open on this route.

**The logarithmic theorem.** If the project gives a positive lower logarithmic density $\eta$ of transcendental $Z_n$, use $Z_n$ and $Z_n^2$ at the same site. Together with 1 these are independent. If $Z_k$ is irrational, at least one of the two directions works with any prescribed pair of unequal rational slopes. Conversely one success certifies irrationality. [`fixed_iff_power_logLower`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/PowerDensity.lean) transfers the same lower bound $\eta$ to the successful indices exactly when the target is irrational. [The local half-saving theorem](../OZDI_asym/OZDI_asym/LogarithmicDensity.lean) gives $\eta=\rho/2$ under its projection and frequency assumptions. [`atomTwo_iff_power_density`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorStructure.lean) relates this test for every target to the preceding rank bound.

**A focused next step.** For $k=1$ try to disprove rationality by forcing one pair of omitted sums to escape rank two, using the eventual even equation or another property of the actual Dirichlet series. A proof that uses only the preserved properties in section 2 cannot do this. The block estimate also explains why repeatedly subtracting rational approximants at a fixed site cannot supply a transverse trace.

## Native work evidence

* The [common schedule](https://github.com/randogelist/attack-on-stokes/commit/df3e19f69abbb6cb31d0137fd1e3dfd4c58d0c70) passed on [Worker 1](https://github.com/randogelist/test/actions/runs/50519250386/job/155880738528).
* The [two-scale comparison and initial rigidity result](https://github.com/randogelist/attack-on-stokes/commit/3711f64f280d316d0b85ded099022ce4aa61f584) passed on [Worker 1](https://github.com/randogelist/test/actions/runs/50520952720/job/155886030788).
* The final target `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchorFrontier:leanArts` at [15b63a4d5c8d](https://github.com/randogelist/attack-on-stokes/commit/15b63a4d5c8de3806638e2dc3c29a5e7a20b47ec) passed on [Worker 1](https://github.com/randogelist/test/actions/runs/50521174772/job/155886734216) from [this private request](https://github.com/randogelist/test/blob/1d54d4f22af51bbf8560a687fb01fa5faa66ef69/requests/dai-anchors-frontier-15b63a4d5c-e01.json). It imports the preceding work and includes the single-scale strengthening. Its endpoint axiom reports list `propext`, `Classical.choice` and `Quot.sound`. Explicit theorem hypotheses such as `CX_BR` remain inputs.

These receipts cover the named native builds. They provide no final certification or database admission.
