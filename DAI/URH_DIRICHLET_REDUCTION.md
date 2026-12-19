# Which theorem can move Universal RH?

**Start with the compact Dirichlet GRH theorem. Use AHVRPNT to investigate the remaining zeros.** The current proofs establish a reduction and a degree-one Dedekind instance. The fixed Universal RH endpoint is open in this argument.

## What the family contains

The [selected family](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L26) starts with the represented data `RHAX00_FAMILY_DATA`, overrides Dedekind by the literal continuation family, and sets the original family to literal Dirichlet. The [eight tags](../The_end_of_rh/UniversalRH/CanonicalFamily.lean#L15-L41) form a [union](../The_end_of_rh/TheEndOfRH/Core/TaggedFamily.lean#L9-L15). Two pairs of tags have identical zero predicates.

| Tags | Readout | What is available |
|---|---|---|
| Original and Dirichlet | [Primitive characters](../The_end_of_rh/DirichletGRH/FromUniversal.lean#L11-L31) | Discharged by `literal_primitive` |
| Represented and literal Dedekind | [Actual continuations](../The_end_of_rh/DedekindRH/LiteralCoverage.lean#L59-L90) | Degree one and the criterion below |
| General Hecke, finite Hecke | Represented strip functions | Need coverage or individual proofs |
| Grand | Selected Langlands data | Need a proof for its marked zeros |
| Motivic | Represented strip functions | Need a proof for its marked zeros |

If the [downward maps](../The_end_of_rh/TheEndOfRH/Providers/Coverage.lean#L11-L36) `hecke`, `dedekind` and `classField` are available for this same family, [Grand covers the Hecke and Dedekind conclusions](../The_end_of_rh/TheEndOfRH/RHOnly.lean#L47-L59). In that case Grand and motivic suffice after Dirichlet. The motivic inclusion into Universal runs in the downward direction.

**Package boundary.** The new `OZDI_asym` files import the project's [compact GRH entry point](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Main.lean#L1-L13) directly. They state the zero predicates and the [field endpoint](../The_end_of_rh/DedekindRH/Statement.lean#L15-L31) in unfolded form. The identification with the tags above follows by inspecting the definitions. There is no import of the two larger family packages into this target. The marked-union split and the analytic hypotheses remain explicit in Lean.

## What GRH buys immediately

[`URHCompactGRH`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCompactGRH.lean) applies `New.grh` for nonvanishing and the project's primitive zero-line theorem for strip zeros. [`universal_iff_remaining`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSectors.lean) deletes the entire character summand from any matching union of marked zeros.

Let $D$ be a fixed finite product of character $L$-functions. If a number field $K$ satisfies

$$
\zeta_K(3+2j)=D(3+2j)\qquad\text{for unbounded }j\in\mathbb N,
$$

then [`field_line_of_sparse_product`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHDedekind.lean) supplies a continuation holomorphic off $1$ and proves the line law for **every** such continuation. A quotient also works when its holomorphy off $1$ is supplied.

1. The comparison value is nonzero. This gives convergence of the ideal series at the matching points, since Mathlib assigns zero to a divergent series.
2. [Uniqueness for sparse samples](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHDirectSeries.lean) recovers the coefficients for $n\ge1$. The argument [isolates the first differing coefficient](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSparseIdentity.lean) as the real argument goes to infinity.
3. The product supplies the continuation. Analytic uniqueness away from the pole identifies all others. A zero of the product in the strip lies on the line by character GRH.

[`field_line_degree_one` and `field_line_rat`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHField.lean) apply this without a factorization hypothesis. In degree one, an ideal of positive norm $n$ contains $(n)$ and the two ideals have equal norm, so they coincide. The ideal counts give Riemann zeta. Factorization for an arbitrary field is still missing.

## What to try for the remaining zeros

The [AHVRPNT readout](../langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean#L124-L212) identifies the arithmetic limit $A(B)$ with the critical resolvent. For a centered completed function $H$ write $R(B)=\Re(H'(B)/H(B))$. The [Hadamard decomposition](../langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean#L20-L83) gives the difference as a nonnegative off-axis integral. This yields $A(B)\le R(B)$. The opposite inequality at one valid anchor would force equality.

[`universal_iff_sparse_exhaustion`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMovingAnchor.lean) gives an alternative when a family of anchors is available. For each remaining object $k$, take $B_{k,j}\to+\infty$ and a single centered divisor, independent of $j$. Under the marked-zero split and the `AxisReadout` assumptions,

$$
\mathrm{URH}\quad\Longleftrightarrow\quad
\forall k,\ \text{for arbitrarily large }j,\quad
B_{k,j}\bigl(R_k(B_{k,j})-A_k(B_{k,j})\bigr)\le 1 .
$$

For the forward implication the divisor is supported on the centered axis. For the reverse, an off-line zero gives, after reflection if necessary, an atom of mass at least one at $(x,y)$ with $x>0$. Its contribution alone satisfies

$$
B\,\frac{B-x}{(B-x)^2+y^2}>1
\qquad\text{whenever}\qquad B>x+\frac{y^2}{x}.
$$

Thus every sufficiently large anchor violates the bound. The threshold may depend on the zero. No density or simultaneous choice over $k$ is needed.

[`AxisReadout.of_estimates`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMovingAnchor.lean) allows a finite approximation $T_j$ and a fixed real $c$. On the same unbounded subsequence it suffices to show

$$
B_j(R_j-T_j)\le c,\qquad B_j(T_j-A_j)\le 1-c.
$$

If a cutoff sequence $T_{j,N}$ tends to $A_j$ for each fixed $j$, the second estimate follows for all sufficiently large $N$ at that $j$ when $c<1$ and $B_j>0$. It is enough to get the first estimate for arbitrarily large $N$ at each good $j$. One can then choose a common cutoff for both inequalities, with no interchange of limits or uniform convergence in $j$. This observation isolates the upper bound on the full resolvent as the missing estimate.

**Research target.** Try $B_j=5/2+2j$ so that the uncentered arguments are $3+2j$. First supply an actual non-Dirichlet object with a [two-sided zero identification](../langlands-assembly/LanglandsAssembly/PoissonLelongTopLevel.lean#L21-L65), [integer multiplicities and reflection](../langlands-assembly/LanglandsAssembly/PoissonLelongCore.lean#L97-L105), and valid decompositions at these anchors. Then derive the two estimates independently from its arithmetic data. The new equivalence leaves these tasks open. Using a different divisor at each anchor would invalidate the proof.

The [prime-power theorem](../LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPNT.lean#L14-L22) takes `hAHVR` and a primitive character. The family extension needs reconstruction for the other indices. The [registered master route](../langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffMaster.lean#L13-L46) also requires literal-to-registered identification and a bridge from abelian to all Dedekind RH. Its [equivalence chain](../langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffMaster.lean#L78-L92) concerns a separately selected registry.

## Where the odd-zeta results enter

For functions with an absolutely convergent reciprocal Dirichlet series and no zeros in $\Re s>1$, holomorphic in $\Re s>1/2$ away from $1$, [remove a signed Dirichlet product](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHRemove.lean) first. It suffices to control the remaining reciprocal samples $D/F$. The [coefficient criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHResidualMass.lean) takes one sequence $g$ whose series matches $D/F$ on unbounded odd arguments. It requires the [logarithmic-density test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFrequency.lean) for $\sum_{n\le X}|g(n)|/\sqrt n$. The [finite panel criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHFiniteUniversal.lean) is another option. The [earlier row identities](URH_HALF_ROW_UNIQUENESS.md) determine direct samples under their stated conditions. Obtaining the needed residual cancellation remains a separate problem.

The [BKQRH projector](../BKQRH_OZI/BKQRH_DUAL_HB/Spine/B14_URHProjector.lean#L11-L37) proves $\mathrm{FullURH}(A\cup\{\text{kernel}\})\iff\mathrm{FullURH}(A)\land\mathrm{OZDI}$. OZDI controls the added kernel. The original family still has to be handled.

## Why the hypotheses matter

[`URHScope`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHScope.lean) checks the entire function $(1-2^{3/4-s})(1-2^{1/4-s})$. It has a convergent reciprocal series to the right of one, reflected zeros, and a nonzero value at $7/8$. The zeros at $1/4$ and $3/4$ show that the [abstract strip conditions](../The_end_of_rh/TheEndOfRH/Core/Family.lean#L41-L56) permit an extra sector violating the line law. No membership in the selected arithmetic family is asserted.

## Native Lean check

[Source 6980501e3794](https://github.com/randogelist/attack-on-stokes/commit/6980501e379401ab4a1427c6921e75be034d821e) · [Worker 1](https://github.com/randogelist/test/actions/runs/50534149468/job/155927176478) · [Build request](https://github.com/randogelist/test/blob/7c4bde75b50bd61ffdb1265b2b314b15f685baac/requests/dai-anchors-dirfive-6980501e37-e01.json)

The `URHMovingAnchor` target covers 69 URH modules. The 31 axiom reports at its end, including `New.grh`, `field_line_rat` and `universal_iff_sparse_exhaustion`, list only `propext`, `Classical.choice` and `Quot.sound`. This is a native Lean check in the pinned project. All theorem hypotheses remain in force. It supplies neither an independent audit of the dependency nor a completed proof of Universal RH.
