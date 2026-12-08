# WX04 — B-Tier native-package index and dependency map

**Assigned endpoint:** WX_PRIME_LOCAL_SPECTRAL_LIMIT  
**Parent target:** FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE  
**Parent theorem:** NumberTheory.Frontdoor.frontdoor_native  
**Classification:** B-Tier source/dependency index; no WX04 compilation or proof pass is claimed.

This file maps the exact reusable project and Mathlib packages for Folder 4, then records which fields of the current WX04 interface can be derived from them. It does not treat the existence of a Lean declaration as evidence that the endpoint has been natively checked.

## 0. Locked target and current package location

The target remains the prime-local spectral limit for the restricted weight-seven Beukers pencil. For each fixed prime \(p\), WX02 supplies a positive residue/Krein intersection \(W_{p,7r}\), and WX03 supplies a fixed-prime cofinal sequence \(r=r_p(n)\) for which the intersection dimension tends to infinity.

Write

\[
d_{p,n}=\dim W_{p,7r_p(n)},\qquad K_{p,n}=7r_p(n).
\]

For a basis coefficient matrix \(X_{p,n}\), define

\[
M_{p,n}=X_{p,n}X_{p,n}^{T},\qquad
G_{p,n}=X_{p,n}T_{K_{p,n}}X_{p,n}^{T}.
\]

The relative positive matrix is

\[
D_{p,n}=M_{p,n}^{-1/2}G_{p,n}M_{p,n}^{-1/2}.
\]

Its positive eigenvalues are the generalized eigenvalues \(\lambda_{p,n,i}\) of the pair \((G_{p,n},M_{p,n})\), indexed by \(1\le i\le d_{p,n}\). The current WX04 interface exposes a scale \(a_{p,n}>0\) and uses the compactified nodes

\[
t_{p,n,i}=\frac{1}{1+a_{p,n}\lambda_{p,n,i}}.
\]

The actual missing issue is not compactness of probability measures on \([0,1]\). It is finding a scale for which the empirical spectral measures are both non-collapsing and uniformly controlled near \(t=0\). The companion [EFFECTIVE_RANK_NORMALIZATION.md](EFFECTIVE_RANK_NORMALIZATION.md) gives a precise sufficient condition.

The specialization is registered as an opt-in library in [Irrationality-operator/lakefile.toml](../../lakefile.toml). The old package-local lakefile and toolchain file have been removed; WX04 follows the parent package's Lean 4.33.0 and committed dependency lock. Do not recreate a separate package or alter the existing default target.

## 1. Project-package index

| ID | Package/module | Reusable declarations or content | WX04 role | Boundary |
|---|---|---|---|---|
| P00 | WX02: [WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean](../WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean) | dimension, basisRow, independent, spans, kappa, rank_lower, heightBudget | Supplies the fixed-prime positive/residue intersection and basis rows | The inhabitant is not established. The WX02 index records that strict positivity of the Beukers form and polynomial integer-height control remain open. |
| P01 | WX03: [WX_FIXED_PRIME_SCALING/Derived_uncompiled.lean](../WX_FIXED_PRIME_SCALING/Derived_uncompiled.lean) | fixedPrimeTruncation, fixedPrimeTruncation_tendsto, fixedPrimeDimension_pos, fixedPrimeDimension_tendsto, wxFixedPrimeScaling_of_kreinRank | Supplies a derived cofinal fixed-prime sequence with positive dimension tending to infinity | The bridge is conditional on WX02.rank_lower and remains uncompiled. |
| P02 | Core: [Core_uncompiled.lean](../Core_uncompiled.lean) | beukersMatrix, beukersEntry, PrimeFamily, Coeff | Exact finite matrix and prime-indexed coefficient carrier | Prepared source; not a native pass. |
| P03 | WX04: [Input_uncompiled.lean](Input_uncompiled.lean), [Normalization_uncompiled.lean](Normalization_uncompiled.lean) | gramSlope, gramValue, SpectralReadout, compactifiedNode, empiricalMeasure; finite trace-scale and normalized-moment identities | Current endpoint interface and first derived finite bridge | The normalization module is prepared and uncompiled; the prime-uniform effective-rank estimate remains open. |
| P04 | Parent FRONTDOOR source: Frontdoor.CodingMeasureEdge, Frontdoor.Definitions, Frontdoor.ProjectAssembly | Exact digit code, alphabet, denominator and parent family | Proves the deformation bounds used after the measures exist | Does not construct the prime-local measures. |
| P05 | Stable parent alias: [NativeImports/Frontdoor.lean](../../NativeImports/Frontdoor.lean) | NumberTheory.NativeImports.FRONTDOOR, FRONTDOOR_CRITICAL_MEASURE | Stable public parent interface | Historical evidence is scoped to the parent FRONTDOOR theorem, not WX04. |
| P06 | Optional AX package: langlands-assembly/LanglandsAssembly/NativeEndpoints.lean | HVRPositiveResolvent, HVRBernsteinGrowth, PrincipalAHVR, PrincipalAHVRPNT | Only relevant to optional WX09 prime-family identification | These are abstract carrier contracts. They do not supply a prime-indexed family \((\nu_p)\), and they are not inputs to the core WX04 library. |

## 2. Pinned native foundation

The active project dependency is NativeMathlib433, declared by the parent Irrationality-operator/lakefile.toml and sourced from LeanCutout/NativeMathlib/Mathlib433. Its retained source is LeanCutout/NativeMathlib/MMSMFoundation.

The operational contract records:

- Lean toolchain: leanprover/lean4:v4.33.0;
- Mathlib source revision: db584cd6d46c92f209a44c0f1c829460d327499d;
- package-specific exact dependency pins;
- native E-backed cache only for authorized compilation.

The following module paths are in that pinned Mathlib source tree. They are reusable source declarations, not a claim that the WX04 target has been compiled.

## 3. Mathlib native-module index

### M01 — Positive-definite matrices

**Module:** Mathlib.LinearAlgebra.Matrix.PosDef

Relevant declarations:

- Matrix.PosDef;
- Matrix.PosSemidef;
- Matrix.PosDef.posSemidef;
- Matrix.PosDef.isHermitian;
- Matrix.PosDef.isUnit;
- Matrix.PosDef.dotProduct_mulVec_pos;
- Matrix.PosDef.trace_pos;
- Matrix.PosDef.mul_mul_conjTranspose_same.

**WX04 use:** prove \(M_{p,n}\succ0\) from linear independence of the coefficient rows. Conceptually,

\[
v^TM_{p,n}v
=v^TX_{p,n}X_{p,n}^{T}v
=\|X_{p,n}^{T}v\|^2>0
\]

for \(v\ne0\), because a nonzero \(v\) annihilating \(X^T v\) would give a nontrivial linear relation among the basis rows.

**Boundary:** this proves the derivative/slope matrix. It does not prove \(G_{p,n}\succ0\).

### M02 — Matrix order and positive square roots

**Module:** Mathlib.Analysis.Matrix.Order

Relevant declarations:

- Matrix.PosSemidef.posDef_iff_isUnit;
- Matrix.PosSemidef.posDef_iff_det_ne_zero;
- Matrix.det_sqrt;
- the matrix CFC square-root API.

**WX04 use:** once \(M_{p,n}\) and \(G_{p,n}\) are proved positive definite, construct the inverse square root and the symmetric relative matrix \(D_{p,n}\). This is the native route for the normalization already written in the WX04 README.

**Boundary:** the CFC API does not provide the positivity hypotheses; they must come from WX02 and M01.

### M03 — Hermitian/symmetric matrix conversion

**Module:** Mathlib.Analysis.Matrix.Hermitian

Relevant declaration:

- Matrix.isSymmetric_toEuclideanLin_iff.

**WX04 use:** identify the real symmetric matrix \(D_{p,n}\) with a symmetric linear map on the finite Euclidean space, so the finite-dimensional spectral theorem applies.

**Boundary:** symmetry alone gives no prime-sensitive eigenvalue distribution.

### M04 — Finite-dimensional spectral theorem

**Module:** Mathlib.Analysis.InnerProductSpace.Spectrum

Relevant declarations:

- LinearMap.IsSymmetric.diagonalization;
- LinearMap.IsSymmetric.eigenvectorBasis;
- LinearMap.IsSymmetric.eigenvalues;
- LinearMap.IsSymmetric.eigenvalue_pos_of_pos;
- LinearMap.IsSymmetric.det_eq_prod_eigenvalues.

**WX04 use:** derive the real eigenvalue list, positivity of the eigenvalues of \(D_{p,n}\), and the characteristic factorization for the generalized pencil:

\[
\det(xM_{p,n}-G_{p,n})
=\det(M_{p,n})\prod_{i=1}^{d_{p,n}}(x-\lambda_{p,n,i}).
\]

This is the native replacement for treating eigenvalue, eigenvalue_pos, and characteristic as unrelated research inputs.

**Boundary:** this diagonalizes a finite matrix at a fixed truncation. It gives no scale, tightness, or limiting measure.

### M05 — Probability measures and weak topology

**Module:** Mathlib.MeasureTheory.Measure.ProbabilityMeasure

Relevant declarations:

- ProbabilityMeasure;
- ProbabilityMeasure.toMeasure;
- ProbabilityMeasure.tendsto_iff_forall_integral_tendsto;
- ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto;
- ProbabilityMeasure.continuous_integral_boundedContinuousFunction.

**WX04 use:** package the finite empirical spectral measure as a genuine probability measure on the compact subtype Icc 0 1. The RCLike version of the weak-convergence characterization applies to the complex Stieltjes kernel.

**Required representation adjustment:** the current empiricalMeasure is a Measure ℝ. For compactness, define the nodes as elements of the subtype Icc 0 1, form the probability measure there, and then push it forward to ℝ. The support statement is then built into the construction.

### M06 — Compactness of probability measures on a compact space

**Module:** Mathlib.MeasureTheory.Measure.Prokhorov

The module provides the instance instCompactSpaceProbabilityMeasure: for compact \(E\), the space ProbabilityMeasure E is compact.

**WX04 use:** because Icc 0 1 is compact, every sequence of empirical probability measures on it has a convergent subnet; with the metrizable compact interval, the required sequential subsequence follows. This derives the existence of a weakly convergent subsequence once the empirical measures have been proved to be probabilities.

**Boundary:** compactness does not prove that the limit has no atom at zero. Finite nodes being strictly positive does not prevent a positive amount of mass from accumulating at zero.

### M07 — Portmanteau open/closed set bounds

**Module:** Mathlib.MeasureTheory.Measure.Portmanteau

Relevant declarations:

- ProbabilityMeasure.limsup_measure_closed_le_of_tendsto;
- ProbabilityMeasure.le_liminf_measure_open_of_tendsto.

**WX04 use:** transfer normalized upper-tail bounds to the limiting mass of neighborhoods of zero, and transfer a uniform positive interior-mass bound to the limit. The exact use is recorded in the effective-rank normalization note.

**Boundary:** Portmanteau transfers a bound that has already been proved for the empirical measures; it does not produce the spectral tail estimate.

### M08 — Native Stieltjes/resolvent transform

**Module:** Mathlib.MeasureTheory.Measure.ResolventTransform

Relevant declarations:

- MeasureTheory.resolventTransform;
- MeasureTheory.integrable_resolvent;
- MeasureTheory.hasDerivAt_resolventTransform;
- MeasureTheory.analyticOn_resolventTransform.

For a real measure and complex parameter, the module's resolvent transform differs from the current baseStieltjes convention only by the sign of the kernel.

**WX04 use:** derive integrability and analyticity of the limiting Stieltjes transform off the support. The weighted response can be treated as the resolvent transform of the finite measure with density \(A_c\) relative to \(\nu_p\), divided by its positive mass.

**Boundary:** this gives analyticity for a fixed measure. Local uniform convergence of the sequence of transforms still needs the compact-set/equicontinuity argument below.

### M09 — Bochner integration

**Module already imported by Core:** Mathlib.MeasureTheory.Integral.Bochner.Basic

**WX04 use:** finite empirical integrals, Stieltjes transforms, boundedness of the kernel on compact subsets off \([0,1]\), and the integral representation of the deformed response.

**Boundary:** local uniform convergence in the complex parameter still needs an explicit compact-set/equicontinuity argument. It should not be assumed as a consequence of pointwise weak convergence.

## 4. Exact map from current WX04 fields to reusable proofs

| Current field | Native/project route | Classification |
|---|---|---|
| slope_pos | M01 plus W2.independent and scalar extension \(\mathbb Q\to\mathbb R\) | Derivable bridge |
| gram_pos | Source Theorem 5.2 Krein identity plus a valid strict-positivity theorem for the actual WX02 subspace | **Upstream open**; WX02's current index flags this proof audit |
| eigenvalue | M02–M04 applied to \(M^{-1/2}GM^{-1/2}\) | Derivable after both positive-definiteness gates |
| scale | Trace normalization proposed in EFFECTIVE_RANK_NORMALIZATION.md | Derivable only after the effective-rank estimate |
| scale_pos | Positive trace of \(D\) | Derivable after gram_pos |
| eigenvalue_pos | M04 | Derivable after gram_pos |
| characteristic | M02–M04 and determinant similarity/congruence | Derivable after the spectral readout |
| subsequence, measure, probability, support_unit, weak_limit | M05–M06, with empirical measures on the compact subtype | Derivable once normalized nodes and finite empirical probabilities are constructed |
| no_zero_atom | Effective-rank moment bound, Markov, M07 | Derivable from the new spectral-tail estimate |
| locally_uniform | M05 weak convergence plus a uniform Lipschitz estimate for \(z\mapsto(z-t)^{-1}\) on compact sets off \([0,1]\) | Derivable bridge |
| deformation_summable | Exact FRONTDOOR digit coefficient bound in PROOF_SPINE.md | Derivable from the parent code-space estimates |
| mass_integrable, mass_positive | Uniform bound \(1\le A_c(t)\le C_b\) and probability of \(\nu_p\) | Derivable |
| numerator_integrable, holomorphic_response | M08, compact support, positive distance from the Stieltjes pole set, and dominated parameter integration | Analytic bridge to formalize |

## 5. Source theorem index and exact limitations

| Source | Result | WX04 use | Limitation |
|---|---|---|---|
| Theorem 5.1 | Two-variable Beukers measure and exact rational off-diagonal moments | Defines \(T_K\) | Does not give a prime-local limit |
| Theorem 5.2(1) | \(M_A=[Z]G_A(Z)=CC^T\succ0\), and real-rooted determinant pencil | Slope positivity and finite spectral readout | Real-rootedness alone does not give a nondegenerate limiting distribution |
| Theorem 5.2(2) | Exact infinite-rank Krein difference-of-squares decomposition | Source of positive/negative quadratic forms | WX02 must prove strict positivity for its actual finite intersection |
| Theorem 6.3(2) | Explicit positive polynomial subspace with \(K=7h\) and dimension at least \(h\) | WX02 positive-side construction | WX02's source audit flags the strict-positivity argument as requiring a reviewed bridge |
| Theorem 6.10(2) | For integer coefficient matrices of polynomially bounded height, \(1\le\det(CC^T)\le(K+1)^hK^{2Ah}\) and quadratic log-growth vanishes | Possible determinant/height input | It controls \(M=CC^T\), not the effective rank of \(D=M^{-1/2}GM^{-1/2}\); rational denominator clearing and polynomial integer-height bounds remain separate |

## 6. Exact downstream boundary

WX04 must produce the same prime-indexed measure family for every later use:

\[
p\longmapsto\nu_p.
\]

WX05 then has to prove linear independence of the centered covariance measures formed from these actual \(\nu_p\). A compactness theorem, a nonzero trace, or a non-atomic limit does not establish that rank.

In particular, the degenerate limit \(\nu_p=\delta_1\) makes every deformed response equal to \(1/(z-1)\), so WX05 is impossible. A nontrivial limit is a necessary WX04 output, not an optional strengthening.

## 7. Recommended order

1. Derive slope_pos from WX02 basis independence using M01.
2. Keep gram_pos blocked until the WX02 strict Krein-positivity audit is discharged.
3. Derive the generalized eigenvalue/characteristic package using M02–M04.
4. Replace the free scale by the trace-normalized scale, conditional on the effective-rank estimate.
5. Prove empirical probabilities on Icc 0 1, then use M05–M06 for a subsequence.
6. Derive no-zero-atom by the normalized tail estimate and M07.
7. Derive local uniform Stieltjes convergence by the compact-set Lipschitz argument.
8. Derive FRONTDOOR deformation integrability and holomorphy from the parent digit bounds.

## 8. Evidence boundary

- Parent FRONTDOOR retains its historical A-Tier evidence.
- This file is a B-Tier native-package index and source-level proof plan.
- The WX04 input remains explicitly uncompiled.
- No WX04 scale, effective-rank estimate, limiting measure, or prime-separation theorem is claimed proved.
- No Lean/Lake/kernel execution, worker submission, final certification, database admission, or publication is claimed.
