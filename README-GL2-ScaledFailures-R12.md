# GL₂ scaled failures · BX84–BX92 · PreLean r4

This additive source overlay targets the narrow band estimate (77) in revision 12 of GL2_ScaledFailures_B-TIER.txt. It leaves the original five GL2ScaledFailures modules unchanged.

## Project target

- Repository randogelist/attack-on-stokes, branch main
- Source baseline 319a2ba5953649296d63558533993ace92ca0b38
- Package The_end_of_rh, Lean and Mathlib 4.33.0
- Module TheEndOfRH.GL2ScaledFailuresR12.main
- Worker target +TheEndOfRH.GL2ScaledFailuresR12.main:leanArts
- Namespace R07GL2.Scaled.R12

The ZIP is a source overlay at repository root. This is a complete replacement for BX84–BX92 r3 under GL2ScaledFailuresR12. The separate Prefix file is a single-file alternative that imports Mathlib and the existing TheEndOfRH.GL2ScaledFailures.main. The separate Standalone file requires only Mathlib and stops at generic Routes. Use one representation of the new declarations in a given target.

## Revision 4

The [Leaner 1 build of r3](https://github.com/randogelist/test/actions/runs/52348695113/job/161910572080) built `Spine.Union`, then exited with code 1. Its sole Lean error was the type mismatch at Grid.lean line 73. The r4 proof first applies the generic union bound to the grid data. It transfers the bound to `violations` by inclusion, simplifying membership in both filters to the same power and height witnesses. This avoids any need for the filters' decision procedures to coincide. The proof of `grid_gap` also omits a tactic the worker reported as unreachable. No definitions, assumptions, theorem statements or imports changed.

The overlay contains 19 Lean modules, 2,374 source lines and 121 theorem declarations.

## Revision 3

The [Leaner 1 build of r2](https://github.com/randogelist/test/actions/runs/52347334594/job/161905846502) exited with code 1. Its sole Lean error occurred in the outer finite cover in `zeroGrid_union_bound` at Union.lean line 54. Lean synthesized a finite existential decision procedure while the original filter used classical decidability. The r3 proof simplifies membership in the existing filters on both sides, then transfers the same power and height witnesses. All theorem statements, hypotheses and imports are unchanged.

The six modules added in r2 were Zeros, Series, Absorption, Contour, Exclusion and Entry.

**Main new statement.** GL2_NATIVE_PROGRESSIONS_OF_NOT_BAND77 takes a positive fixed J, a NativeEuler input, MomentInput, DiskInput, and the existence of an allowed prime modulus in each sufficiently large window. If (77) fails, there are fixed positive c, a, C and C₀ and arbitrarily large U and R = 100 J² log U with |T(U)| ≥ c reference77(U). Write Q = exp R and H = Q exp(−C R/log R). In each such window there is at least one admissible modulus. At every admissible modulus with Q < q ≤ 2Q there is a set of at least H generators. Every generator in that set has frequency ≤ min(1,C₀/R) and squared residue order ≥ H and > Q^0.99. For every j from 1 through J its Gaussian sum has magnitude at least U^0.00000003, its squared residue character is nontrivial, and the corresponding twist has at least aR zeros with multiplicity at Re s ≥ 0.9333155 and |Im s| ≤ 2. Those J squared residue characters are pairwise distinct for that generator. The zero locations may differ across powers. The moment and disk estimates are assumptions.

GL2_NATIVE_CONCENTRATION_269 states the corresponding lower count on each sufficiently large threatening scale. It does not need a prime existence hypothesis because it is an implication for each eligible modulus. GL2_NATIVE_BAND77_OF_RELAXED_271 compares the count with the weaker one-modulus exclusion from §87. GL2_NATIVE_BAND77_OF_RAW_284 uses the grid estimate before logarithmic simplification. GL2_NATIVE_BAND77_OF_EULER combines the alternatives.

## Target and routes

For a native CuspEigen vector F, nativeT F U sums xᵥ¹³ log(qᵥ) over good places with U < qᵥ ≤ 2U and U^0.216663 < xᵥ < U^0.2166674. Here xᵥ = ‖eigenvalue F v‖². The block uses the project's finite_good and omits the actual F.bad. Band77 uses Mathlib little-o at real infinity and the exact logarithmic expression for a₂ at c₂ = 0.43015.

GL2_NATIVE_BAND77 retains the r1 disjunction with separate declarations ending in OF_264, OF_271 and OF_286. For the r2 disjunction, supply one complete row of the following table for the same Euler data and vector.

| Route | Estimates to instantiate for the actual twists | Open test | Derivation in the new source |
| --- | --- | --- | --- |
| BX84–86 | Tail261 on the upper conductor, restricted to high orders and cutoffs ≥ 1 | Test264 | Enlarge r to r+1. Derive Few263, compare the growing cutoff with the lower count and eliminate every threatening scale. |
| BX87–88 | MomentInput and DiskInput for a fixed positive J | Relaxed271 | Deduct the omitted-factor and low-order losses, derive JointMoments and Contour270, then Product267, PeakConcentration and the one-modulus contradiction. |
| BX92 | Raw284, the per-power and per-height logarithmic estimate | Test286 | Simplify to Entry284. Sum over all powers and integer centers, obtain the bound in (285), then compare it with the lower count. |

In every route, the excluded case is a fixed positive multiple of the reference function on arbitrarily large scales. This gives the full real-scale limit. The proof never chooses a single power or height uniformly across the violating characters.

## Analytic data and scope

**Entire functions.** EntireTwist requires analyticity throughout ℂ and nonvanishing for Re s > 1. Its zero set in [0,1] × [v−2,v+2] is finite by compactness and isolated zeros. The package constructs the finite support, restricts it to the required left edge, uses analyticOrderNatAt for multiplicities, and derives positivity there. The lower edge for (264) is 0.933315. The fixed-power and grid edges are 0.9333155.

**Common coefficients.** EulerData specifies ideal indices, norms, coefficients, prime-to-modulus predicates, character evaluations, residue characters, frequencies and finite caps. The same coefficients define the Dirichlet series and the Gaussian polynomial on 1 < N ≤ floor(U²⁰). EulerData.Continuation supplies an entire twist and convergence to it on Re s > 1 for every nontrivial squared residue character. The identity theorem gives uniqueness for these data. A unit function fills the unused trivial-square entries. NativeEuler.progression excludes those entries for generators when 2J ≤ R.

**Native specialization.** NativeEuler identifies prime indices, both norms, and the first coefficient away from a fixed finite set containing F.bad. It uses the BX89 trace polynomial on the actual squared Hecke modulus. The target still omits exactly F.bad. Supplying the intended family of ideals and characters, all higher coefficients, completeness of the cap and the analytic continuation remains an external obligation. The interfaces alone do not characterize an automorphic Euler product.

**Estimates.** MomentInput requires second, fourth and omitted-product bounds together with weight, order-image and individual order-fiber bounds on the initial cap. Absorption derives the finite budget with C = 4K + 8. DiskInput requires the three-circles bound and estimates on the vertical, horizontal and tail contributions. Contour chooses a positive zero cutoff and derives the exponent 0.000000013. Relaxed271 requires at some allowed modulus for each sufficiently large R at most Q exp(−R/√(log R)) generators whose J powers all have at least R/log R counted zeros. The source derives this test from Test271 and separately uses the relaxed bound to deduce (77) given the estimates. Neither test is established for the actual twists. The fixed-J result does not cover growing J.

The three scales are separate. The first uses R = U^(1/4000000). The second uses R = 100 J² log U. For the third, R = log Q = t³² with t = U^(3/3200000000). Thus J = floor(t⁸), the centers are 5b for |b| ≤ floor(t⁴), and the cutoff is t⁴. Raw284 starts with C j (Q/R) (log U + r² log(2 + R/r²)), where r = t⁴. After increasing C, Entry284 has the one-entry bound C j Q log(t) / t²⁴. The union gives at most 3 C Q log(t) / t⁴, smaller than Q / t² eventually.

## Further proof components

- BX84–85 include finite cancellation at distinct poles, division of a quadratic factor, numerical margins and the finite weighted good-height split. The full analytic argument for (261) remains external.
- BX89 includes the polynomial identity, discriminant certificate, absolute majorant, trace decomposition and 15τ+1 < 24.06. The Euler series bounds (272)–(274) still need analytic proofs in Lean.
- BX90 includes propagation over stages, the ten-term bound given the ratio table and a rational bound for the coefficient in (277). The ratio table, distribution and limiting density argument for (275) are outside the candidate.
- BX91 includes the bounded-sequence selection lemma given divergence of the increments. The Gaussian cutoff, pole estimates and distinct-zero conclusion (278) remain outside the candidate.
- GL2_NATIVE_BAND77_OF_CX_LIT_SYM uses the existing local laws, Satake comparison and lift conjecture. The combined GL2_SCALED_AND_BAND_OF_CX_LIT_SYM also needs the existing comparison rows and invokes the original theorem for its scaled-failure component.

## Evidence and outstanding work

The modular import graph and generated representations undergo static inspection. The count of declarations includes private theorems. A separate native result for r4 is required to establish compilation.

WX01 and WX03 are still open. Neither (182) nor the three alternative tests is proved by this package. The fixed slope does not supply the unbounded orders required by (41).
