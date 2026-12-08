# WX02 — B-Tier native-package index and source map

**Endpoint:** WX_KREIN_PADIC_INTERSECTION  
**Parent target:** FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE  
**Parent:** NumberTheory.Frontdoor.frontdoor_native  
**Classification:** B-Tier derivation/index; no WX02 native build or proof pass is claimed.

This index records which existing Lean packages can be reused for WX02, what their exact evidence establishes, and what they do not establish. A module being present in a repository is not native-work evidence. A native work pass is not final certification.

## 1. Locked mathematical object

For \(h\ge1\), the paper's explicit positive-polynomial construction uses

\[
K=7h,\qquad
W_K=\{x^{2h}(1-x)^hQ(x):Q\in\mathbb Q[x]_{<4h}\}.
\]

The negative Krein constraints are

\[
\int_0^1P(x)\psi^-_{m,\nu}(x)\,dx=0,
\quad 0\le m<h,\quad \nu=0,1,2,
\]

where

\[
\psi^-_{m,\nu}(x)
=x^m\bigl((-\log x)^\nu-(-\log x)^{5-\nu}\bigr).
\]

The paper defines \(V_K^+\) as the kernel of these \(3h\) rational linear functionals on the \(4h\)-dimensional space \(W_K\), and states

\[
\dim_{\mathbb Q}V_K^+\ge4h-3h=h.
\]

For the prime-local residue map

\[
\mathfrak r_{p,h}:
\mathbb Q^{7h+1}\longrightarrow\mathbb Q^{m_{p,h}},
\]

the intended intersection is

\[
W_{p,h}=V_K^+\cap\ker\mathfrak r_{p,h}.
\]

The desired quantitative endpoint is

\[
\dim_{\mathbb Q}W_{p,h}\ge\delta_ph
=\frac{\delta_p}{7}K
\]

for some \(\delta_p>0\) and all sufficiently large admissible \(h\).

## 2. Native-package index

### N00 — Certified FRONTDOOR parent

| Field | Record |
|---|---|
| Package | Irrationality-operator |
| Public declaration | NumberTheory.Frontdoor.frontdoor_native |
| Source | Frontdoor/ProjectAssembly.lean, Frontdoor/Definitions.lean |
| Evidence | Historical strict A-Tier terminal receipt |
| Reuse | Exact parent code space, rational coefficient representation, and fixed K=7h indexing |
| Limitation | Does not construct a Beukers/Krein positive subspace or a prime residue kernel |

This is the certified geometric parent. Its A-Tier status does not transfer to WX02.

### N01 — Positive Euler recurrence

| Field | Record |
|---|---|
| Package | attack-on-zeta |
| Module | OddZetaConditional/Zeta7PositiveEuler.lean |
| Relevant declarations | harmonic_nonneg, diff_eq_harmonic, positiveEulerPartial_nonneg, zeta7_positiveEuler_bounds |
| Native evidence | Built as a compatible dependency in the recorded ZETA7 carry-witness work |
| Request | zeta7-carry-witness-802f5ab8-e01-r1 |
| Source commit | 802f5ab86056542cff07a635b68cf2cfa1720775 |
| Worker | leaner-e-01 |
| Current source blob | e46a70fb22888a3b45c8627331693dce401a87d2 |

The current source blob is identical to the source blob at the recorded dependency-build revision.

**Reuse:** exact positive rational recurrence and positivity of an Euler partial-sum sequence.

**Do not infer:** positivity of the two-variable Beukers Gram form, a positive polynomial subspace, or a residue-intersection dimension estimate.

Evidence: attack-on-zeta/calibration/ZETA7_CARRY_NATIVE_WORK_PASS.json.

### N02 — Euler–Hankel conditional native work pass

| Field | Record |
|---|---|
| Package | attack-on-zeta |
| Target | +OddZetaConditional.Zeta7EulerHankelWorkCheck:leanArts |
| Source commit | c08b6e118703d4e277dc288fb4943522ee69621e |
| Request | zeta7-euler-hankel-c08b6e11-e07-r1 |
| Worker | leaner-e-07 |
| Result | Native work pass, exit 0 |
| Built modules | PositiveRationalApproximation, Zeta7EulerHankel, Zeta7EulerHankelAxioms, Zeta7EulerHankelWorkCheck |

The work check verifies the conditional Euler–Hankel receiver. Its core takes EulerMomentModel, MomentToDeterminantBridge, MomentToChebyshevBridge, and DenominatorAdmission as explicit arguments. The optional closed wrapper depends on four named research axioms.

**Reuse:** finite-dimensional determinant/variational receiver patterns and explicit separation of positivity from arithmetic admission.

**Do not infer:** that the Beukers positive subspace has been constructed, or that the Euler moment model is the Beukers measure.

Evidence: attack-on-zeta/calibration/ZETA7_EULER_HANKEL_NATIVE_WORK_PASS.json.

### N03 — Actual Euler positive-moment construction

| Field | Record |
|---|---|
| Package | attack-on-zeta |
| Module | OddZetaConditional/Zeta7EulerMomentConstruction.lean |
| Relevant declarations | eulerError_moment_readout, gramEnergy_integral_readout, polynomialValue_nonzero_positive, gramEnergy_pos, ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION |
| Source classification | Prepared source |
| Matching native work-pass receipt | Not located in the current calibration register |

This module gives a useful proof pattern: express a quadratic form as an integral of a positive weight times a polynomial square, prove that a nonzero polynomial is nonzero on a positive-measure open set, and obtain strict Gram positivity.

**Reuse:** the proof architecture for strict positivity of a concrete Gram form.

**Do not infer:** that this Euler-error measure is \(\Omega_7\), or that its Gram matrix is \(G^{(7)}_A(\zeta(7))\). The source is not a WX02 proof and is not recorded as natively checked.

### N04 — Euler variational construction

| Field | Record |
|---|---|
| Package | attack-on-zeta |
| Module | OddZetaConditional/Zeta7EulerVariationalConstruction.lean |
| Relevant declarations | errorGram_posDef, pencilDet_cast_formula, pencilSlope_pos, rootError_le_gramEnergy, rootError_attained |
| Source classification | Prepared source |
| Matching native work-pass receipt | Not located in the current calibration register |

The module converts a strict Gram positivity contract into positive definiteness of a finite matrix, then into a determinant and variational statement.

**Reuse:** matrix-level consequences after strict positivity is proved.

**Do not infer:** that the positive-measure contract is available for the Beukers pencil, or that the module supplies the p-adic kernel intersection.

### N05 — Satake Gram-energy package

| Field | Record |
|---|---|
| Package | langlands-assembly |
| Modules | SoftATierExactPLSISatakeGramEnergy, SoftATierExactPLSIPositiveSatakeGramReduction |
| Relevant declarations | SATAKE_DEFECT_GRAM_FORM_NONNEG, SATAKE_BALANCED_ENERGY_EQ_GRAM_TRACE, SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN, GRAM_ENERGY_COMPLETENESS_IFF_BALANCED_MOMENT_COMPLETENESS |
| Classification | Soft A-Tier conditional package |
| Native work pass | Explicitly recorded as false |

These modules establish generic rank-one Gram identities and implications under explicit completeness/reduction arguments.

**Reuse:** a model for separating a positive Gram identity from the external completeness hypothesis.

**Do not infer:** finite-dimensional Beukers positivity, a p-adic residue map, or a positive-subspace dimension bound.

Evidence: langlands-assembly/SOFT_A_TIER_POSITIVE_SATAKE_GRAM_REDUCTION.json.

### N06 — Native rational pole-pencil core

| Field | Record |
|---|---|
| Package | native-kernel |
| Module | Zeta7Native/PoleMomentPencil_uncompiled.lean |
| Relevant declarations | syntheticSplit_eval, quotientByRoots_length, momentDeterminantCore_eval |
| Classification | Prepared core-only candidate; filename explicitly marks it uncompiled |

**Reuse:** finite rational pole division, residue evaluation, and determinant-pencil arithmetic after the spectral matrix has been defined.

**Do not infer:** analytic compatibility with the Beukers functional, positive definiteness, or a native pass.

### N07 — Polynomial lattice and decay edges

| Field | Record |
|---|---|
| Package | selfcontained zeta 7 |
| Modules | Zeta7Spine/PolynomialLattice.lean, Zeta7Spine/QuadraticDecay.lean |
| Relevant declarations | scaled_eval_is_integer, rational_polynomial_floor, quadratic_decay_threshold |
| Classification | Prepared/static source; no matching native pass identified for these modules |

**Reuse:** denominator clearing and elementary exponential-versus-polynomial comparisons.

**Do not infer:** height control for a rational basis of \(W_{p,h}\).

### N08 — Existing WX02 source interface

| Field | Record |
|---|---|
| Package | Irrationality-operator |
| Module | FRONTDOOR_SPECIALISATION_1/WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean |
| Declaration | WX_KREIN_PADIC_INTERSECTION |
| Classification | Uncompiled interface |

The interface has now been refactored. It defines the exact constraint submodule, WX01 residue linear map, kernel, intersection, and the intersection dimension as its actual finrank. Its record keeps these obligations separate:

- source dimension lower bound for the constraint subspace;
- strict positivity of the actual Beukers quadratic form;
- an eventual row-count density bound;
- a spanning, independent basis of the exact intersection;
- rational numerator/denominator height control.

The old free rank_lower field has been removed. The theorem WX_KREIN_PADIC_INTERSECTION.rank_lower is now derived in Derived_uncompiled.lean from rank-nullity and the row-count density input. The scale is kappa = rowDensity / 7. The coefficientMatrix readout is also exposed for WX04.

**Reuse:** exact finite-dimensional source/residue intersection and derived rank-nullity endpoint.

**Limitation:** source dimension, source Gram positivity, row-count density, and basis-height estimates remain explicit inputs. The derived module is uncompiled.

### N09 — WX01 source/residue construction

| Field | Record |
|---|---|
| Package | Irrationality-operator |
| Modules | WX_PADIC_RESIDUE_MAP/Input_uncompiled.lean; Source_uncompiled.lean; Valuation_uncompiled.lean; Residue_uncompiled.lean; Kernel_uncompiled.lean; Assembly_uncompiled.lean |
| Classification | Prepared source; all modules remain uncompiled |

The WX01 package has been extended beyond its base record:

- Source_uncompiled.lean expands the literal weight-seven rational pencil into finite shifted-pole terms.
- Valuation_uncompiled.lean isolates the deepest p-adic denominator layer.
- Residue_uncompiled.lean constructs the padded source-derived matrix with rowCount = 2 p^2 and proves its rank is at most p.
- Kernel_uncompiled.lean proves exact rational rank-nullity, a kernel dimension bound, an intersection dimension bound for every rational subspace, and real-kernel/span compatibility.
- Assembly_uncompiled.lean exposes WX01_NATIVE_CONSTRUCTION and WX01_NATIVE_INPUT.

The strongest reusable theorem for WX02 is WX01.intersection_dim_of_positive_dimension: for every rational subspace V of the coefficient space,

\[
\operatorname{finrank}(V)-p
\le
\operatorname{finrank}(V\cap\ker\mathfrak r_{p,h}).
\]

In particular, once the source Krein-constraint subspace has dimension at least h, the concrete WX01 construction gives intersection dimension at least h-p. This is stronger than using the padded row count 2p^2.

**Reuse:** exact rational residue matrix, its source-derived rank bound, and the general subspace-intersection estimate.

**Limitation:** these WX01 files are themselves marked uncompiled. They do not prove source Krein positivity, a height-controlled basis of the intersection, or the remaining WX02 source-dimension theorem.

### N10 — Pinned finite-dimensional linear algebra

The required abstract theorem is ordinary rank-nullity for the restriction of a linear map to a finite-dimensional subspace. The intended formalization uses the repository's pinned Lean 4.33.0 / Mathlib revision and should reuse its LinearMap kernel, range, and finrank API.

This is a library dependency, not an already existing project theorem for WX02. Exact declaration names and imports must be confirmed on the assigned native worker; no local Lean execution is permitted.

## 3. Source theorem index

The uploaded paper Zetahyperbolic (3) (1) (1).pdf is the mathematical source for the Beukers/Krein side.

| Source | Result | WX02 use | Boundary |
|---|---|---|---|
| Theorem 5.2(1), pp. 23–24 | \(M_A=[X]G_A^{(7)}(X)=CC^T\succ0\) for independent polynomial rows | Proves derivative-matrix positivity once the basis is independent | Does not prove positivity of \(G_A^{(7)}(\zeta(7))\) |
| Theorem 5.2(2), pp. 23–24 | Exact infinite-rank Krein difference-of-squares decomposition | Defines the actual positive and negative moment constraints | Does not by itself give a finite rational subspace |
| Theorem 5.2(3), p. 24 | Existence of finite-dimensional positive/negative polynomial subspaces by orthogonality and rational polynomial approximation | A second route to an \(h\)-dimensional positive subspace | Degree and coefficient-height bounds are not quantified as \(K=7h\) |
| Theorem 6.3(2), pp. 32–33 | Explicit \(K=7h\), \(4h\)-dimensional polynomial space and \(3h\) rational constraints; claimed \(\dim V_K^+\ge h\), positive Beukers matrix, and determinant upper bound | Exact intended source of PositiveKreinRow | The positivity argument needs a separate proof audit; see §4 |
| Theorem 6.10(2), p. 40 | Vanishing quadratic growth of \(\log\det(C_KC_K^T)\) for polynomially bounded integer coefficient matrices | Height target for a later spectral determinant estimate | Does not produce a polynomial-height basis of the residue/Krein intersection |
| Section 7, p. 51 | Proposes intersecting p-adic residue-annihilating subspaces with the positive Krein cone | Motivates WX01–WX02 | Explicitly a future route, not a proved intersection theorem |

## 4. Proof audit: positive subspace and height

### 4.1 Dimension of the source positive space

The dimension count in Theorem 6.3(2) is direct:

- \(\dim_{\mathbb Q}W_K=4h\);
- there are \(3h\) rational linear constraints;
- rank-nullity gives \(\dim_{\mathbb Q}V_K^+\ge h\).

The prepared PositiveKreinRow in Core_uncompiled.lean matches the polynomial coefficient formula

\[
P(x)=x^{2h}(1-x)^hQ(x)
\]

and the three families of negative moment constraints, subject to the exact zero-based coefficient indexing.

### 4.2 Strict positivity needs a reviewed bridge

Theorem 5.2(2) expresses the Beukers quadratic form as a sum of positive-square terms minus negative-square terms. Theorem 6.3(2) kills the first \(3h\) negative moments.

Its remaining positivity argument invokes concentration of \(x^{2h+m}(1-x)^h\) on \([1/2,1]\). Since \(Q\) is an arbitrary rational polynomial and may change sign, the coefficient \(\ell^1\)-upper bound alone does not establish the sign of each remaining paired moment product.

Therefore the explicit positive-definiteness assertion must be checked by a stronger estimate or replaced by a rigorously quantified construction. It is not safe to import the dimension count as if it also proved Gram positivity.

The alternative Theorem 5.2(3) construction is based on orthogonality to the negative Krein functions and approximation of a strictly positive finite-dimensional \(L^2\) Gram space by rational polynomials. It is a useful fallback, but its degree and height bounds must be quantified before it can replace the fixed \(K=7h\) interface.

### 4.3 Coefficient height is a separate obligation

Theorem 6.3(2) normalizes basis polynomials by

\[
\sum_j |q_{i,j}|\le1
\]

and gives an upper bound on the positive determinant. This is a rational coefficient-size normalization.

Theorem 6.10(2), by contrast, assumes polynomially bounded integer coefficient matrices. A rational basis with bounded numerators and denominators does not automatically yield an integer basis with polynomially bounded entries after common-denominator clearing.

Consequently, the current heightBudget fields do not yet discharge the hypothesis of Theorem 6.10(2). A separate denominator-clearing or integer-basis height theorem is required.

## 5. B-Tier derivation: the exact WX02 rank lemma

Let \(V_{p,h}\le\mathbb Q^{7h+1}\) be the actual positive subspace, and let

\[
R_{p,h}:\mathbb Q^{7h+1}\to\mathbb Q^{m_{p,h}}
\]

be the linear map represented by residueMatrix. Restrict it to \(V_{p,h}\). Rank-nullity gives

\[
\begin{aligned}
\dim(V_{p,h}\cap\ker R_{p,h})
&=\dim V_{p,h}-\operatorname{rank}(R_{p,h}|_{V_{p,h}})\\
&\ge\dim V_{p,h}-m_{p,h}\\
&\ge h-m_{p,h}.
\end{aligned}
\]

Thus the quantitative conclusion follows from the explicit residue-row estimate

\[
\exists\delta_p>0,\ h_p,\quad
\forall h\ge h_p:\quad
m_{p,h}\le(1-\delta_p)h.
\]

Then

\[
\dim W_{p,h}\ge\delta_ph
=\frac{\delta_p}{7}K.
\]

This is the exact route to the current kappa field, with

\[
\kappa_p=\delta_p/7.
\]

The lemma does **not** prove that the residue-row estimate holds. That estimate belongs to the WX01/WX02 arithmetic boundary.

If \(G_{p,h}\) is strictly positive definite on \(V_{p,h}\), then its restriction to \(W_{p,h}\) remains strictly positive definite. The derivative matrix \(C C^T\) is also strictly positive definite for any linearly independent rational basis matrix \(C\), by Theorem 5.2(1).

## 6. Exact blockers before WX02 can be closed

| ID | Obligation | Current status |
|---|---|---|
| WX02-A | Turn the literal PositiveKreinRow predicate into the actual finite-dimensional rational subspace | Prepared definition; uncompiled |
| WX02-B | Prove strict positivity of the Beukers form on that subspace, or replace it with a quantified Theorem 5.2(3) construction | Open source-to-Lean bridge |
| WX02-C | Prove \(m_{p,h}\le(1-\delta_p)h\) eventually | Not supplied by WX01 |
| WX02-D | Derive the intersection dimension by rank-nullity | Elementary once A–C are available |
| WX02-E | Obtain a rational basis and prove the required numerator/denominator height growth | Open |
| WX02-F | Preserve the positive determinant and \(CC^T\) estimates after basis normalization | Open |
| WX02-G | Match the chosen degree sequence to the fixed-prime scaling in WX03 | Open |

## 7. Recommended implementation order

1. Preserve the current source-positive-space definition and prove its rational linear-subspace closure and dimension bound.
2. Audit the Theorem 6.3(2) strict-positivity argument. Do not silently use the asserted positivity as a native theorem.
3. Define the WX01 residue matrix as an actual LinearMap and identify its kernel with the existing residueKernel.
4. Prove the generic restricted rank-nullity lemma, parameterized by rowCount.
5. Add the source-specific eventual row-count bound when WX01 supplies it; derive kappa rather than storing it as an unexplained input.
6. Establish a separate polynomial-height integer-basis bound. Do not infer it from rational \(\ell^1\)-normalization.
7. Only then construct basisRow, prove independent and spans, and expose the exact matrix readouts needed by WX03/WX04.

## 8. Evidence boundary

- Parent FRONTDOOR retains its historical A-Tier evidence.
- This index is B-Tier preparation and static source inspection.
- The existing WX02 and WX01 Lean interfaces remain uncompiled.
- No WX02 native work pass, kernel audit, final certification, database admission, or publication is claimed.
- No local Lean/Lake/kernel execution was performed.


## 9. WX02 implementation update — 2026-12-08

The first actual endpoint implementation is now present:

- Input_uncompiled.lean defines the exact rational constraint submodule and the exact WX01 residue-kernel intersection.
- Derived_uncompiled.lean proves the generic finite-dimensional rank-nullity bound and specializes it to WX02.
- The endpoint dimension is the finrank of the literal intersection, not a free field.
- kappa is derived from the explicit row-density margin.
- WX03 now imports the derived WX02 module; WX04 receives the coefficientMatrix through the same dependency chain.
- The opt-in FrontdoorSpecialisation1 library registers the new derived module.

The following remain explicit, unproved inputs: source dimension, strict Beukers Gram positivity, eventual residue-row density, and height-controlled basis existence. The source row-density estimate has not yet been constructed from the pole/jet formula.

No compilation or kernel audit was run. All new Lean files remain marked uncompiled.


## 10. Stronger constructed-WX01 specialization

The WX01 source package now exposes a rank bound stronger than its padded row count:

\[
\operatorname{rank}(\mathfrak r_{p,h})\le p.
\]

Its Kernel_uncompiled.lean module proves the general subspace estimate

\[
\dim(V\cap\ker\mathfrak r_{p,h})\ge\dim V-p.
\]

WX02 Derived_uncompiled.lean imports that theorem and specializes it to the literal Krein-constraint subspace. Thus, conditional only on the source dimension input \(\dim V_h\ge h\),

\[
\dim W_{p,7h}\ge h-p.
\]

For the constructed WX01 family, choosing \(\delta_p=1/2\) gives the stronger fixed-prime threshold

\[
h\ge2p
\quad\Longrightarrow\quad
\dim W_{p,7h}\ge\frac h2=\frac{K}{14}.
\]

The same \(\delta_p=1/2\) also satisfies the generic row-count field because the constructed matrix has exactly \(2p^2\) padded rows, so the weaker row-count threshold \(h\ge4p^2\) is available as well. The rank-based theorem is the preferred route for the concrete WX01 construction.

All these declarations are prepared Lean source. Neither WX01 nor WX02 has a matching native work pass yet.
