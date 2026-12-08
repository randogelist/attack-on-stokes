# WX05 — B-Tier native package index

**Endpoint:** WX_PRIME_COVARIANCE_MOMENT_RANK  
**Parent:** FRONTDOOR_SPECIALISATION_1  
**Branch inspected:** main  
**Classification:** B-Tier source/package index; not a proof or native work pass.  
**Purpose:** identify reusable native declarations before extending the WX05 endpoint.

This index is specific to WX05. The upstream WX01–WX03 package map is in [WX03's native index](../WX_FIXED_PRIME_SCALING/B_TIER_NATIVE_INDEX.md).

## 0. Exact contract being developed

The current source contract is [Input_uncompiled.lean](Input_uncompiled.lean):

WX_PRIME_COVARIANCE_MOMENT_RANK P ν

Given a finite injective prime tuple \(v:\mathrm{Fin}(d)\to\mathcal P_0\), a rational \(x>1\), and a cutoff \(n\), it requires one injective block \(J:\mathrm{Fin}(d)\to\mathbb N\), fixed before the complementary digits are sampled, such that \(J_i\ge n\) and for product-almost every code there is a real digit-block point \(u\) at which every denominator mass is positive and the covariance matrix has nonzero determinant.

The matrix already defined in [Core_uncompiled.lean](../Core_uncompiled.lean) is

\[
M_{i\ell}(c,u;J)=
\frac{1}{C_{p_i,c(u)}}
\int t^{J_\ell+1}
\left(\frac{1}{x-t}-\mathscr R_{p_i,c(u)}(x)\right)d\nu_{p_i}(t).
\]

The target is not merely pointwise nondegeneracy of a family of measures. Its quantifier requires a **single block \(J\)** for almost every frozen complement.

## 1. Native package index

The package files below are present in the pinned native source tree
LeanCutout/NativeMathlib/MMSMFoundation, selected by
LeanCutout/NativeMathlib/Mathlib433. Their source availability is established by static inspection; no compilation is claimed here.

| ID | Native package / exact source | Reusable native content | WX05 use | Limitation |
|---|---|---|---|---|
| N05-01 | Frontdoor.CodingMeasureEdge | DigitCode, codeLaw, finite uniform digit laws, exact prefix-cylinder mass | Product law on the actual FRONTDOOR code space; finite-block conditioning | Supplies digit independence, not prime covariance rank |
| N05-02 | Frontdoor.NativeCodingMeasure | codingMeasure_grid_bound, product-law to real-code map | Keeps the digit-space probability and its geometric image aligned | Geometric grid estimates do not distinguish prime-local measures |
| N05-03 | Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan | SignedMeasure, JordanDecomposition, positive and negative finite-measure parts | Convert a real signed covariance combination into a difference of finite positive measures | Does not itself prove the covariance measures are independent |
| N05-04 | Mathlib.MeasureTheory.Measure.WithDensity | Measure.withDensity and integral/measure identities | Multiply both Jordan parts by (t^{n+1}) to remove the possible atom at zero | Requires the density and support hypotheses to be checked |
| N05-05 | Mathlib.Topology.ContinuousMap.Polynomial | polynomialFunctions, polynomialFunctions_separatesPoints | Polynomial moments form a separating algebra on a compact interval | The moment-to-measure argument still needs weighted measures and integral identities |
| N05-06 | Mathlib.Topology.ContinuousMap.Weierstrass | polynomialFunctions_closure_eq_top, continuousMap_mem_polynomialFunctions_closure | Uniform polynomial approximation on [0,1] | Must transfer approximation to integrals using finite-measure bounds |
| N05-07 | Mathlib.Topology.ContinuousMap.StoneWeierstrass | polynomialFunctions.starClosure_topologicalClosure | Complex/star-algebra version if the measure receiver uses bounded complex-valued functions | Real-valued moment measures suffice for the first WX05 lemma |
| N05-08 | Mathlib.MeasureTheory.Measure.FiniteMeasureExt | Measure.ext_of_forall_mem_subalgebra_integral_eq_of_polish and complete/countable variant | Equality of finite measures from equality of integrals on a point-separating function algebra | Requires the exact bounded-continuous-function algebra adapter |
| N05-09 | Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real | Measure.ext_of_integral_eq_on_compactlySupported, integralPositiveLinearMap_inj | Alternative measure-uniqueness route after extending polynomial moment equality to all continuous functions | Regularity and compact-domain instances must be supplied |
| N05-10 | Mathlib.MeasureTheory.Measure.ResolventTransform | resolventTransform, hasDerivAt_resolventTransform, analyticOn_resolventTransform | Native Stieltjes/resolvent analyticity and derivative infrastructure for later WX07/WX09 transport | Does not prove a prime-indexed measure family or the digit-variation Jacobian |
| N05-11 | Mathlib.LinearAlgebra.Matrix.Determinant.Basic, Mathlib.LinearAlgebra.Matrix.ToLin, Mathlib.LinearAlgebra.Matrix.ToLinearEquiv | Matrix.det, vecMul_injective_iff, nondegenerate_iff_det_ne_zero, determinant/right-inverse bridge | Convert independent selected moment columns into the exact nonzero Jacobian determinant | Matrix entries must first be shown to be the correct covariance moments and the transpose/column convention must be matched |
| N05-12 | Mathlib.LinearAlgebra.LinearIndependent.Lemmas, Mathlib.LinearAlgebra.FiniteDimensional.Basic/Lemmas, Mathlib.LinearAlgebra.Basis.VectorSpace | Linear independence, finite-dimensional basis extension, rank/finrank results | Select d independent late moment vectors from a spanning tail | Cannot establish the moment-tail spanning hypothesis; a proof-body candidate is in MomentTailSelection_uncompiled.lean |
| N05-13 | Mathlib.MeasureTheory.Measure.Prod, Mathlib.MeasureTheory.Integral.Prod, Mathlib.MeasureTheory.Measure.FiniteMeasurePi | Product measures, finite-product integration, independent coordinate laws | Conditional integration over a fixed finite digit block and its complement | The conditioning event must genuinely depend only on the complement |
| N05-14 | Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass | Null-singleton/no-atom interfaces | Express and propagate the no-atom-at-zero hypothesis | WX04 must actually provide ν_p({0})=0 for the selected limit |

### Native moment-determinacy route

The intended native chain is:

1. Decompose a finite signed covariance combination into its Jordan positive and negative measures (N05-03).
2. Multiply both by \(t^{n+1}\) using withDensity (N05-04). The no-atom-at-zero condition is what allows equality after this multiplication to recover equality away from zero and then on the whole interval.
3. Vanishing of all tail moments gives equality of the integrals of every polynomial against the two weighted measures.
4. Polynomial density on [0,1] (N05-05–N05-07), together with finite-measure continuity, gives equality of the measures by N05-08 or N05-09.
5. The assumed linear independence of the original signed covariance measures forces the coefficient vector to be zero.
6. Therefore every tail of the covariance-moment vectors spans ℝ^d. N05-12 then selects d independent moment vectors in that tail.

This is a reusable **pointwise-code** theorem. For each full code at which the covariance measures are independent, it gives a late block whose determinant is nonzero at that code. It does not show that the block is independent of its own digits or measurable from its complement; see Section 5.

## 2. Existing project AX packages: what they do and do not supply

| ID | Project package | Exact source | Usable contract | WX05 boundary |
|---|---|---|---|---|
| AX05-01 | HVRPositiveResolvent | langlands-assembly/LanglandsAssembly/NativeEndpoints.lean | One probability measure, support on [0,1], moments, a resolvent and its local/upper-half-plane identification | A single object; it is not a map p ↦ ν_p |
| AX05-02 | HVRBernsteinGrowth | same | One root-scale limit and the stated variation identity | No prime-indexed spectral family or covariance-rank statement |
| AX05-03 | PrincipalAHVR | same | One abstract operator/Hilbert/vector and determinant/ODE fields | Its present exactSpectralMeasure field identifies its spectral measure with zeroMeasure; it does not supply a nontrivial ν_p |
| AX05-04 | PrincipalAHVRPNT | same | One prime-statistic/zero-statistic reconstruction contract | One statistic object, not a prime-indexed family of measures |
| AX05-05 | copied AX inhabitants | langlands-assembly/LanglandsAssembly/ATierableAxiomEndpoints.lean | Explicit axiom inhabitants hvrResolventEndpoint, hvrBernsteinEndpoint, principalAHVREndpoint, principalAHVRPNTEndpoint | These are research axioms visible to the kernel audit, not theorems proved by the native endpoint type definitions |
| AX05-06 | registered object-matching precedent | sieg-und-heil/MasterPackage/RegisteredTwinRibs.lean, AXTwinLink.lean | Exact matching packets identify one selected moment sequence with registered HVR/AHVR endpoint coordinates | The precedent is for one selected sequence/sector; it does not establish a uniform prime-indexed family |
| AX05-07 | deprecated one-point link | sieg-und-heil/MasterPackage/AXOnePointLink.lean | Historical identification contract | Explicitly deprecated as over-identifying one registered AHVRPNT object with every primitive-character endpoint; do not reuse |

The optional WX_AX_PRIME_FAMILY_IDENTIFICATION in WX09 is the correct place for a family-level identification. WX05 must not treat the mere existence of an HVR or AHVR AX object as proof of primewise covariance separation.

## 3. Mapping the native packages to the WX05 proof obligations

| Sub-obligation | Needed statement | Native package candidates | Status |
|---|---|---|---|
| WX05-A: covariance derivative | Derivative of the normalized resolvent under digit a_j is the centered moment divided by its mass | Core formula; N05-10 for resolvent differentiation; quotient rule | Exact formula is already encoded in covarianceMatrix; source-level proof bridge remains to be written |
| WX05-B: signed-measure formulation | σ_{p,c,x}=C_{p,c}^{-1}((x-t)^{-1}-R_{p,c}(x))ν_p is finite and has no atom at zero | N05-03, N05-04, N05-14 | Conditional on WX04 support, finite mass, and no-atom fields |
| WX05-C: moment-tail separation | Linear independence of σ_1,…,σ_d, plus no atom at zero, implies every tail of their moment vectors spans ℝ^d | N05-03–N05-09 | B-Tier derivation identified; native proof not yet prepared |
| WX05-D: finite-dimensional selection | Tail spanning yields d distinct exponents with nonzero determinant at each fixed full code | N05-11–N05-12 | Ordinary finite-dimensional algebra; the selected block may depend on the full code |
| WX05-E: leave-one-block-out and fixed-block uniformization | Select a block without using its own digits, then obtain one J that works for almost every complement | N05-13 plus a new uniformization argument | **Open.** Pointwise moment selection gives J=J(c), which may depend on the selected digits themselves |
| WX05-F: prime separation | Centered covariance measures are linearly independent for almost every full code in the actual prime-sensitive measure family | WX04 prime-sensitive measure construction, source p-adic fingerprints, possible WX09 matching | **Open and upstream-dependent** |
| WX05-G: mass positivity | C_{p,c(u)}>0 on the selected digit box | Positive deformation A_c(t)>0, positive ν_p, finite integral | Prove from the exact WX04 support/probability contract; not a substitute for rank |

## 4. Exact obstruction and the current WX04 dependency

The current WX04 README proves a collapse diagnostic for the unscaled compactification:

\[
\nu_{p,K}\Rightarrow\delta_1
\qquad\text{for every fixed }p.
\]

For \(\nu_p=\delta_1\), every positive deformation is still supported at \(t=1\), so

\[
R_{p,c}(x)=\frac1{x-1}
\quad\text{and}\quad
\sigma_{p,c,x}=0.
\]

Thus every row of the WX05 covariance matrix is zero. No determinant argument, matrix-rank lemma, or Fubini step can repair this. The present spectral realization is obstructed before WX05.

A positive WX05 instantiation requires WX04 to deliver more than “no atom at zero”: it must provide a **noncollapsed, prime-sensitive** family whose centered covariance measures satisfy the required linear-independence condition. A positive scale \(a_{p,K}\) in WX04 is only construction data until its limiting measures and prime separation are proved.

## 5. Frozen quantifiers and a safe fallback route

The existing WX05 contract is deliberately stronger than pointwise moment spanning:

\[
\forall n\;\exists J\;\forall^{\text{a.e. complement}}c_{J^c}\;
\exists u\;\det M(c_{J^c},u;J)\ne0.
\]

The moment-determinacy argument in Section 1 gives, at best,

\[
\forall n\;\forall^{\text{a.e. full code}}c\;
\exists J=J(c,n)\;\exists u=c|_J\;
\det M(c|_{J^c},u;J)\ne0.
\]

The selected block can depend on its own digits. Conditioning on the complement is therefore not justified by this pointwise statement. A separate leave-one-block-out selection theorem is needed before a countable or finite cover by complement-measurable rank events can be used.

A separate sufficient alternative worth investigating is a **finite-cover block criterion**: for each n, choose finitely many late blocks J_1,…,J_m with complement-measurable rank events E_{J_r}, such that their union has complement measure at most ε_n, and the conditional Schwartz–Zippel bound on each E_{J_r} is δ_n, with

\[
\varepsilon_n+m_n\delta_n\longrightarrow0.
\]

This is not yet a replacement for the frozen WX05 contract: WX06 would need the corresponding conditional product-measure estimate, and the finite-cover growth bound must be proved. It is recorded as a possible route, not a closed theorem.

## 6. Prepared Lean bridge

[MomentTailSelection_uncompiled.lean](MomentTailSelection_uncompiled.lean) now contains a proof-body candidate for the pure finite-dimensional implication:

\[
\text{every late moment tail spans }\mathbb R^d
\Longrightarrow
\text{there is a distinct }d\text{-index late block with independent moment vectors}.
\]

It uses the native independent-subfamily/basis-extension route, reindexes the resulting basis by Fin d, and proves that independent columns give a nonzero determinant via the native matrix injectivity/determinant equivalence. The module is registered in the opt-in FrontdoorSpecialisation1 Lake library but is not imported into the top-level receiver. It remains explicitly uncompiled; no Lean elaboration or worker result is claimed.

## 7. First work batch for this folder

1. Preserve the existing WX_PRIME_COVARIANCE_MOMENT_RANK input type.
2. Formalize the signed covariance measure and the exact derivative/moment identity.
3. Prove the pointwise-code moment-tail spanning lemma from finite-measure moment determinacy, using N05-03–N05-09.
4. Isolate finite-dimensional block selection as a separate theorem using N05-11–N05-12.
5. Keep prime covariance-measure independence, leave-one-block-out selection, and fixed-block uniformization as separate open obligations; do not merge them into one opaque AX.
6. Revisit the WX04 scale only through its own prime-sensitive spectral proof. Do not mark WX05 as satisfied while the δ_1 collapse remains.

## 7. Evidence boundary

- This index is a static map of reusable source packages and exact interfaces.
- Native source presence does not imply a native work pass for WX05.
- No new global axiom, sorry, proof placeholder, or unconditional T3 conclusion is introduced here.
- The parent FRONTDOOR A-Tier theorem and the existing WX05 interface are unchanged.
- All new theorem work remains uncompiled until an explicitly assigned native E: worker is authorized and returns request-bound evidence.
