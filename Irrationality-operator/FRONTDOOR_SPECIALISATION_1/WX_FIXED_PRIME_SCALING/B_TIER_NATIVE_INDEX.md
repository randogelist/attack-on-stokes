# WX03 — B-Tier native package index

**Assigned endpoint:** WX_FIXED_PRIME_SCALING  
**Parent:** FRONTDOOR_SPECIALISATION_1  
**Branch inspected:** main  
**Purpose:** index reusable native/project packages for the WX03 derived bridge and upstream WX02 rank construction.  
**Evidence:** static source inspection only; no Lean/Lake execution or native result is claimed.

## 0. Exact endpoint and first structural reduction

The folder's Lean contract is WX_FIXED_PRIME_SCALING P W1 W2, with fields:

- truncation : PrimeIndex P → ℕ → ℕ;
- positivity and atTop growth of each fixed-prime truncation;
- positivity and atTop growth of W2.dimension p (truncation p n).

WX02 no longer stores kappa or rank_lower as free fields. Its Input_uncompiled.lean defines the literal Krein-constraint subspace, the exact WX01 residue kernel, their intersection, and the intersection finrank. It keeps an eventual row-count density margin delta_p as an explicit arithmetic input.

WX02 Derived_uncompiled.lean defines kappa_p = delta_p / 7 and proves WX_KREIN_PADIC_INTERSECTION.rank_lower by restricting the residue map to the source subspace and applying finite-dimensional rank-nullity:

    finrank (V_h ∩ ker R_{p,h}) ≥ finrank(V_h) - rowCount(p,h).

Using finrank(V_h) ≥ h and rowCount(p,h) ≤ (1-delta_p)h gives the required linear bound. Thus WX03 is derived **conditional on the source-dimension, positive-Gram, row-density, and height-controlled-basis inputs in WX02**. It is not a second independent prime-distribution theorem.

For each fixed \(p\), choose \(h_0(p)\) from W2.rank_lower p and set

\[
h_p(n)=h_0(p)+n+2,\qquad K_p(n)=7h_p(n).
\]

Then \(h_p(n)\to\infty\), \(K_p(n)\to\infty\), and

\[
\dim W_{p,K_p(n)}
\ge 7\kappa_p h_p(n)
\ge 7\kappa_p(n+1)\longrightarrow\infty.
\]

Thus the four WX03 proof fields follow from the derived WX02 rank_lower theorem and elementary order/filter lemmas. The constants \(h_0(p)\) and \(\kappa_p\) may depend on \(p\); WX03 does not ask for uniformity across primes.

**Important interface check:** the current WX02 Lean interface states the lower bound for every sufficiently large \(h\). If the source construction only provides a cofinal *admissible* subsequence, the WX02 interface must encode that admissibility and a cofinal selector explicitly. Do not silently strengthen a sparse source result to all \(h\).

**Lean/paper index convention:** in the paper \(K=7h\) labels the polynomial degree cutoff, whereas the Lean accessor \(\texttt{W2.dimension}\ p\ h\) takes the scale index \(h\). Thus \(\texttt{W2.dimension}\ p\ h\) represents \(\dim W_{p,7h}\). The WX03 record stores \(h_p(n)\); its corresponding paper cutoff is \(K_p(n)=7h_p(n)\). WX04 consumes the \(h\)-index. Do not pass \(K_p(n)\) to the Lean dimension accessor.

## WX03 local proof subspine

The canonical public assembly is [main-endpoints/Endpoint_uncompiled.lean](main-endpoints/Endpoint_uncompiled.lean). Its three supporting proof files are [supplication_01/Truncation_uncompiled.lean](supplication_01/Truncation_uncompiled.lean), [supplication_02/RankLower_uncompiled.lean](supplication_02/RankLower_uncompiled.lean), and [supplication_03/DimensionLimit_uncompiled.lean](supplication_03/DimensionLimit_uncompiled.lean). The original Derived_uncompiled.lean is a compatibility import only. The existing declaration names, record type, proof bodies and upstream WX02 assumptions are preserved.

## Public readout and isolated target

The facade additionally exports wxFixedPrimeScaling_rank_lower, proved by the supplication_02 bound fixedPrimeRankLower_at_truncation. It retains the full degree K = 7h along the exact WX03 record, with no second selector or additional premise. The ASCII-named [WorkCheck_uncompiled.lean](WorkCheck_uncompiled.lean) imports the facade alone and exercises this readout and every record field. See [main-endpoints/README.md](main-endpoints/README.md) for its exact native work-check target. All new code remains uncompiled.

## Concrete WX01 rank-bound reuse

The WX02 Derived_uncompiled.lean declaration WX_KREIN_PADIC_INTERSECTION.constructed_intersection_lower_bound proves h-p <= kreinResidueDimension P (WX01.constructed P) p h from the source dimension bound. WX03 supplication_04 uses it directly to construct h=2*p+n+2, and the facade exports the resulting record plus rank-loss, linear-growth and degree readouts. This avoids the generic choice of threshold and the quadratic padded-row bound, without changing the existing main-chain constructor. The upstream positivity and actual WX02 inhabitant remain open. No native compilation evidence is claimed.

## 1. Direct package index

| ID | Native/project package | Reusable declarations or content | WX03 role | Evidence / limitation |
|---|---|---|---|---|
| WX03-P00 | FRONTDOOR_SPECIALISATION_1/WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean + Derived_uncompiled.lean | exact intersection finrank, source dimension/positivity, row-density margin, derived kappa and rank_lower, basis/span/height fields | **Direct parent.** Supplies the derived linear lower bound from which WX03 is constructed | Explicit input interface and prepared rank-nullity proof; remains uncompiled |
| WX03-P01 | Mathlib/Order/Filter/AtTopBot/Tendsto.lean | Filter.tendsto_atTop_mono, StrictMono.tendsto_atTop, eventual lower-bound characterisation of Tendsto _ atTop atTop | Proves truncation and dimension divergence by comparison | Source present in LeanCutout/NativeMathlib/MMSMFoundation; package native compilation is not asserted here |
| WX03-P02 | Mathlib/LinearAlgebra/Dimension/RankNullity.lean | LinearMap.rank_range_add_rank_ker, Submodule.rank_quotient_add_rank | Upstream WX02: converts residue-map rank/codimension information into kernel-dimension estimates | Reusable rank-nullity mathematics; does not itself prove the required p-adic rank bound |
| WX03-P03 | Mathlib/NumberTheory/Padics/PadicVal/Basic.lean and PadicVal/Defs.lean | Rational/integer/natural p-adic valuations; factorial and binomial valuation results (Legendre/Kummer interfaces) | Upstream WX01/WX02: exact valuation bookkeeping for residue rows and coefficient bounds | Generic p-adic arithmetic only; no Beukers residue map is supplied |
| WX03-P04 | Mathlib/NumberTheory/Padics/PadicNorm.lean, PadicNumbers.lean | Nonarchimedean norm on ℚ, completion ℚ_p, valuation topology | Optional upstream local-limit/topological route if the fixed-prime construction is formulated in ℚ_p | Not needed for the formal implication WX02 ⇒ WX03 |
| WX03-P05 | Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean, Matrix/FiniteDimensional.lean, Mathlib/LinearAlgebra/Vandermonde.lean | Finite determinant identities, finite-dimensional matrix spaces, Vandermonde nonsingularity | Upstream WX01/WX02: finite residue matrices, exact minors and rank witnesses | Algebraic infrastructure; no p-adic valuation estimate is automatic |
| WX03-P06 | Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean | Finite-dimensional orthogonal-complement and projection dimension results | Possible support for the positive-space side of WX02 | Hilbert orthogonality only; it is **not** the paper's indefinite Krein pencil and must not be identified with it |
| WX03-P07 | port-base/OddZeta/Arith/Valuation.lean | OddZeta.VGe, valuation bounds for sums/products/powers, coefficient-product valuation lemma | Candidate reusable p-adic estimate layer for WX01/WX02 | Project source outside the current Irrationality-operator Lake dependency graph; import/port required before reuse |
| WX03-P08 | port-base/OddZeta/Arith/Bricks.lean | Polynomial-brick and pole-brick coefficient valuation bounds; factorial and floor-multiple bookkeeping | Candidate for local Taylor/pole coefficient estimates in WX01 | Separate project source; not a direct proof of fixed-prime intersection growth |
| WX03-P09 | attack-on-zeta-odd/Zeta7Spine/AffineMomentDeterminant.lean | Exact finite Bernoulli polynomial moments, harmonic-seven terms, pole polynomial and rational residues | Source candidate for the actual finite Beukers pencil used upstream of WX01/WX02 | Separate opt-in package; not in the current Irrationality-operator Lake graph |
| WX03-P10 | attack-on-zeta-odd/Zeta7Spine/WeightedVandermonde.lean | Weighted Hankel = Vandermonde-transpose · diagonal · Vandermonde; exact determinant and nonsingularity | Finite determinant/rank support for upstream moment blocks | Separate opt-in package; no p-adic fixed-prime growth theorem |
| WX03-P11 | attack-on-zeta-odd/Zeta7Spine/PolynomialMomentFunctional.lean | Rational moment functional, finite Hankel quadratic values and exact numerator-sign certificates | Supports exact finite rational moment computations feeding the Beukers pencil | Separate opt-in package; does not construct W_{p,K} |
| WX03-P12 | attack-on-zeta-odd/Zeta7Spine/LagrangeRemainder.lean, PartialFractionBridge.lean | Finite polynomial division, residue-cofactor and partial-fraction identities | Supports explicit residue-map construction in WX01 | Separate opt-in package; source endpoints are not evidence of native elaboration |
| WX03-P13 | Irrationality-operator/NativeImports/Frontdoor.lean | Stable imports for the parent FRONTDOOR theorem and critical Hausdorff measure | Context only: supplies the geometric code space used later by WX08 | Not used in the WX02 ⇒ WX03 implication |

## 2. Package and pin facts

The current Irrationality-operator/lakefile.toml declares:

- package IrrationalityOperator;
- Lean toolchain leanprover/lean4:v4.33.0;
- dependency NativeMathlib433 at ../LeanCutout/NativeMathlib/Mathlib433;
- opt-in library FrontdoorSpecialisation1, excluded from the existing default target;
- the WX01–WX09 source modules as explicit globs.

The Mathlib433 source pin is:

    db584cd6d46c92f209a44c0f1c829460d327499d

The source provider for that package is LeanCutout/NativeMathlib/MMSMFoundation. Its README explicitly distinguishes a recorded source/import closure from native elaboration; this index therefore does not label these source files as compiled passes.

The separate attack-on-zeta-odd/Zeta7Spine package also uses Lean 4.33.0 and the same Mathlib revision. Its ADMISSION.md records source endpoints and immutable requests but says native execution/results are UNKNOWN. It is a reuse candidate, not an already certified dependency of this specialization.

## 3. Negative matches and exclusions

1. Mathlib/NumberTheory/Harmonic/Int.lean proves a **2-adic** valuation formula for ordinary harmonic numbers. It does not establish the corresponding formula for arbitrary fixed odd primes \(p\ge11\).
2. Mathlib/Analysis/Convex/KreinMilman.lean is the Krein–Milman extreme-point theorem. It is not the indefinite Krein-space decomposition in the uploaded Beukers source.
3. The moving-prime results in the zeta-seven notes (for example \(K/2<p\le K\) or \(K=2p-1\)) do not supply a fixed-\(p\), \(K\to\infty\) family.
4. Generic p-adic valuation, matrix determinant, and finite-dimensional packages do not prove the required rank estimate without the explicit residue map and the actual positive subspace.

## 4. B-Tier indexed proof plan for Folder 3

| Step | Exact task | Reused package | Output |
|---|---|---|---|
| 3.1 | Freeze the WX02 rank contract and its admissible truncation quantifier | WX03-P00 | Exact parent hypothesis; no new axiom |
| 3.2 | Choose \(h_0(p)\) from rank_lower p and define \(h_p(n)=h_0(p)+n+2\) | WX03-P00 | Explicit fixed-prime truncation |
| 3.3 | Prove truncation_pos and truncation_tendsto | WX03-P01 | First two WX03 fields |
| 3.4 | Compare \(\dim W_{p,7h_p(n)}\) with \(7\kappa_p h_p(n)\) | WX03-P00, WX03-P01 | Positivity and divergence of dimensions |
| 3.5 | Export the result as a derived theorem/module in this folder | WX03-P00–P01 | WX_FIXED_PRIME_SCALING constructed from WX02 |
| 3.6 | Keep the source-side burden in WX01–WX02 | WX03-P02–P12 | Actual residue-map and positive-intersection proof; not discharged by this bridge |

## 5. Exact open boundary

**WX03's formal implication is elementary once WX02's stated rank lower bound is available.**

The unresolved theorem is upstream:

\[
\dim\left(V_{7h}^{+}\cap\ker\mathfrak r_{p,7h}\right)
\ge 7\kappa_p h
\quad\text{for all sufficiently large admissible }h.
\]

That requires the actual source-defined positive subspace, the exact rational residue map, a rank/codimension estimate, and the coefficient-height bounds. Neither the generic Mathlib packages nor the existence of the Lean interfaces supplies those facts.

**Prepared bridge:** Derived_uncompiled.lean now proves WX03 from the WX02 rank-lower interface and is included in the opt-in Lake glob. It remains uncompiled until an explicitly assigned native worker is authorized. No source package, CI request, or theorem evidence is promoted by this index.


## WX02 stronger input path

The generic WX02 rank_lower theorem derives a linear dimension bound from the eventual row-count margin. For the concrete WX01 constructed residue matrix, WX02 additionally exposes rank_lower_of_constructed: the exact WX01 kernel package proves rank at most p, so

\[
\dim W_{p,7h}\ge h-p.
\]

With the selected density margin \(1/2\), this yields \(K/14\) dimension already for \(h\ge2p\), improving the generic padded-row threshold \(h\ge4p^2\). This specialization is available when the WX02 record is built over WX01.constructed P and its rowDensity is constantly \(1/2\). It remains uncompiled.
