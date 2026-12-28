# RoyalCourtWOB · BX01–BX13 · PreLean r1

**Start at `RoyalCourtWOB.main` and inspect `TACHTSIS_WOB_BX_CS_PRODUCT`.**
It takes the countable-support order, a single product point and the explicit ground and forcing inputs. It returns the r7 schedule, sampled readings for the same hierarchy and the separation statement for one transitive set.

**Evidence.** This is a source candidate. Only static source and packaging checks have been performed on the additions. Neither an unconditional realization nor a ZF relative-consistency theorem has been verified in Lean. The [r7 worker result](https://github.com/randogelist/test/actions/runs/52243748895/job/161559061965) applies to the [earlier source](https://github.com/randogelist/attack-on-stokes/tree/bef553da7c3b043c00c842523787716243706f82/RoyalCourtWOB). The original r7 declarations are retained.

**Target.** The last clause of [Tachtsis §6(1)](https://doi.org/10.1017/jsl.2024.71) concerns the implication from a free ultrafilter with a well-orderable base on ω to extension of each proper filter on ω. The paper proposes a countermodel using an old Sacks product over L. Its ambient extension W provides the schedule. The candidate inner class M provides the ultrafilter, its base and order, and a particular proper filter with no extension in M. The ambient universe can have extensions of that filter.

## Reading the declarations

All entry points below are in `RoyalCourtWOB` with prefix `TACHTSIS_WOB_BX_`. The new supporting definitions are in `RoyalCourtWOB.ProductModel`.

| Suffix | Conclusion and scope |
|---|---|
| CS_PRODUCT | Expands the inputs for the countable-support body order. Gives Scheduled, SampleReads and SetSeparation together. |
| JOINT | Shorter version for ProductInputs. The language uses fixedData of the very same request codes, digit order and constant book. |
| CLASS | ZFLaws, ObjectWob, the obstruction at blockedCode and failure of ObjectBPI in that class. |
| REDUCTION | Transfer of the witnesses to one transitive set using the r7 semantic reflection theorem. |
| UNIFORM | Optional route through cofinal cuts. Requires factored decisions at the earlier-code fiber. |
| COMPARISON | Identification with a supplied class M, conditional on HierarchyComparison for M. |
| MISSING_EXTENSION | Produces an ambient extending ultrafilter whose family code is absent from the class. |
| SEMANTIC | Consistency in a supplied calculus under a sound reading of its sentences in the comparison class. |
| RELATIVE | Transfer between three abstract calculi using two finite interpretations. The forcing premise includes proofs of the translations of both special sentences. |

## Where the construction advances

* **BX01–BX05.** FrontRound treats a shared product state. The proof visits its finite list of cells, derives dense reading conditions and transfers bounds on ground lists. The rational counting proof includes independent duplication and a second-moment bound. A least-code recursion chooses refinements and an unbounded set of digits. The scheduled range then decides every real by inclusion or disjointness. Its upward closure is the explicit free ultrafilter.
* **BX06–BX07.** The trace calculation recovers the actual r7 matching algorithm. A route hits a rectangle exactly when each finite precision admits a sampled hit. Compactness supplies a single path. Numerical tests give the same frames, and recursion through the predecessor lists recovers both legs on eventually-zero inputs. The reconstructed catalog still ranges over every current fiber parameter. A finite recipe suffices for a family-membership query.
* **BX08–BX11.** BookProduct restricts old coordinate assignments to countable support. Erasing and replacing one entry give an equivalence with a complementary assignment and a tree index. Factor lifts a complementary dense name to a coded product test and projects the original filter. Cone transport gives the genericity and recovery of matched images. One truth law for the recipe gives BranchOpen. The direct joint proof avoids the optional tail construction.
* **BX12–BX13.** Comparison uses internal stage recursion, agreement of atomic tests on common environments, closure under slices and a minimality condition. The code derives agreement of the stages and the classes. The syntactic part extracts finite proof support and transports a derivation between calculi. The full-universe obstruction uses the ambient ultrafilter extension theorem.

## Remaining Lean obligations

`Obligations.tsv` maps every BX to its source and external inputs. In particular these mathematical constructions still have to be supplied for the intended forcing interpretation.

1. Interpret the old indices, dense codes, tree enumeration, name codes and ground operations in L. Build a product point in the forcing semantics. In BookProduct, oldness and membership in the list of names are predicate parameters.
2. Realize the actual name-reading plans, compatible grafts and fusion limits. Instantiate the cylinder board with joint count tables, perfect intersections and oldness of the deterministic run.
3. Prove the coded complementary dense-name and truth laws for old Sacks forcing. Link the numerical recursion and its evaluations to the chosen ground interpretation. The abstract hull equality alone supplies no forcing truth lemma.
4. Instantiate the comparison class as L(ℝ) with its closure and minimality properties. FullHeight is an external chain certificate in this formulation.
5. Formalize the intended syntax, Gödel interpretation and forcing interpretation. Semantic reflection in Lean's ZFSet universe does not turn a consistency hypothesis for ordinary ZF into a transitive set model. The intended ground argument uses one finite proof at a time.

## Package

The ZIP is a source package with `lakefile.toml`, `lean-toolchain`, `RoyalCourtWOB/main.lean` and its full import closure. The selected module facet for a future native check is `+RoyalCourtWOB.main:leanArts`. The toolchain is Lean 4.33.0 with Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. The separate standalone edition flattens the same module graph behind one Mathlib import. Use one edition at a time.

`Modules.tsv` is in import order. `Declarations.tsv` indexes named declarations. `StaticChecks.txt` reports text inspection and source counts. The paper reference is RoyalCourtWOB_B-TIER.txt, revision 1. Workflow notes were observed at provider main `d6e45427d42404ef1dc0b6e3962c917522965e30`. No provider pin was changed.
