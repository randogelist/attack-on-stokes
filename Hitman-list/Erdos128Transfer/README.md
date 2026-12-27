# Erdős 128 · BX26.11–BX26.14 · PreLean r5

**Native work-check candidate, 27 December 2026.** This package covers the transfer arguments, finite profiles and integer vertex subsets. The paper reference is ERDOS128_B-TIER.txt, equations (20)–(36). It targets the R2.H3 work on Hitman #26 in attack-on-stokes/main.

The entry module is `Erdos128Transfer.main`. The package belongs at `Hitman-list/Erdos128Transfer` in the research checkout. The relative dependency on `../../LeanCutout/NativeMathlib/Mathlib433` uses that checkout’s Lean 4.33.0 foundation. The assigned work check is `+Erdos128Transfer.main:leanArts` on `leaner-e-08`. This source revision makes no claim about the worker result.

## Native work check r5

The [r4 retry on Leaner 8](https://github.com/randogelist/test/actions/runs/52044793299/job/160921824021) finished with build exit 1. In PentagonCounts, the kernel timed out checking `full_bounds` and `edge_positions`. Three private lemmas now check the two chord orientations and the cycle edge on the finite labels alone. The real-valued proofs use these lemmas and symmetry. In PetersenCounts, `sum_deviation_sq` now rewrites both diagonal conditionals before substituting the equal index. The public statements, hypotheses and toolchain are unchanged.

## Changes in r4

The r3 build stopped in `Graph.max_degree_envelope` because `sub_nonneg.mpr` needed `AddRightMono (ι → ℝ)`. The weighted graph module now imports `Mathlib.Algebra.Order.Pi` for pointwise order on functions. Bisection, Transfer, Codegree and Proportional inherit the same instances. All definitions, statements and proof bodies are unchanged from r3.

## Changes in r3

The package includes the Lake configuration, manifest and toolchain pin. The shared imports select Mathlib modules for finite sums, simple graphs, linear algebra and tactics. The rank estimate follows from the dimension of the image of an injective map and the dimension bound for a submodule. The transfer and counting proofs have more explicit rewrite steps and local resource limits. The mathematical hypotheses are unchanged.

## Main results to check

| Lean declaration in Erdos128Transfer | Statement or purpose |
|---|---|
| `complementary_halves` | Fractional bisection with combined internal cost at most the square of the total mass divided by 16. The sharp two-site example is in `sharp16`. |
| `main` | One of the six specified tests on an expensive half produces the strict transfer (24). |
| `residual` | Failure of (24) excludes the six tests and implies (32) and, for regular degree 1/3, the strict bound in (34). |
| `Graph.strict24_finite` | A transfer exists exactly when some feasible index has strictly lower cost. |
| `Graph.finite_escape_iff` | For a nonempty finite weighted graph, a sparse half exists exactly when every expensive feasible index passing (20) admits (24). |
| `finite_to_integer` | Under the finite descent condition at uniform weights, obtain a subset of size floor(n/2) satisfying the integer edge bound. |
| `integer_pentagon` | Obtain that integer conclusion from a five-block decomposition, size bounds and (27). |
| `integer_petersen` | Obtain it from the reduced Petersen certificate, with its graph obligations explicit. |

The ordered incidence sum in `SparseSubset` counts each induced edge twice. Its inequality is therefore 25 times that sum at most n². An arbitrary strict improvement can leave the cost above 1/50. The finite-minimum argument explains why universal strict descent suffices.

## Derivations added in r2

* **Rounding, Integer and FiniteProfiles** derive the singleton test (20), eliminate fractional coordinates, index each saturated profile by a subset and a pivot, and extract a floor-half from a uniform fractional half. There are at most N·2ᴺ indices before filtering. The index is a mathematical finite set over real capacities, with no executable search promised.
* **PentagonCounts** builds the ten trials from actual weights, proves their feasibility and sums the nominal cost and the missing and extra edge contributions. The graph-to-partition argument producing the required sizes and (27) from high density remains to be formalized.
* **PetersenCounts** specifies all thirty omission choices. The two incidence moments and the spread bound follow from the finite masks and local star data. The factor 20/9 in (36) is sharp for the deviation inequality. Input data still include the normal and exceptional classes, actual trials and their graph cost comparisons. The finite count proofs use ordinary Lean `decide` with local resource bounds.
* **Equilibrium** embeds normalized equilibrium rows into the rank theorem and replaces generic price perturbations with a finite grid argument. It assumes the row representations at the grid points. Extremality, finite branch expansion and equilibrium existence are separate inputs.

## Inherited proof structure

Weighted, Moment, Bisection and Simple contain the weighted graph model, simple-graph adapter and proof candidate for (29). Transfer, Proportional and Codegree give (22), (24), the block test, the unsorted form following (33) and (34). Pentagon, Petersen, Rank and Certificates contain the prior charging inequalities, averaging, two-ray argument and test interfaces. The stronger quantitative variance correction and sorted integral proof of (33) remain on paper.

## Evidence and limits

The package has 19 Lean modules and 221 theorem declarations including private helpers. Static inspection covered the local import graph, the 30 edge positions, the public declarations and placeholder tokens. Independent integer arithmetic checks for r2 covered the two mask tables, 1,024 binary spread cases, and 836,872 rounding inputs on 6,228 labeled triangle-free graphs of orders 1 through 6. These checks cannot establish elaboration, kernel acceptance or the general conjecture.

**WX26-H3 remains open.** No proof of universal transfer coverage or exact import of the external R2.H3 declaration is included. The six-test condition `Graph.CoversLocal` is sufficient. The exact equivalence in `Graph.finite_escape_iff` instead allows any valid transfer.
