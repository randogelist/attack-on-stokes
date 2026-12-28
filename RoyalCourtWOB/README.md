# Royal Court WOB · PreLean r5

**Entry module**  RoyalCourtWOB.main

**Question**  Does a free ultrafilter on ω with a well-orderable base imply that every proper filter on ω has an ultrafilter extension? This is the last clause of [Tachtsis, §6(1)](https://doi.org/10.1017/jsl.2024.71). ObjectBPI here concerns filters on ω.

**Evidence**  This package contains conditional Lean source prepared for review. Only static checks have been performed. There is no Lean build, kernel result or worker submission. No separation result or relative consistency theorem is claimed. Obligations.tsv records every original S01–S08 item and the outstanding realization work.

## Start with the conditional reduction

TACHTSIS_WOB_R5_REDUCTION describes one transitive set S carrying the same reals as the ambient universe, the semantic schemas ZFLaws, a free ultrafilter with a well-orderable base, and the particular proper filter built from the graph with no internal ultrafilter extension. The four witnesses carried down together are the ultrafilter, its base, its order and the obstructed filter.

The parameters already contain substantial mathematics. Fix a well-ordered collection of old reals, initial-segment listings L, request codes R for conditions and names, the digit order P, a common branch sequence with readings and genericity data W, and a family of tree books. The proposed construction uses the same W and the same language on both sides. Over these data the entry point asks for three proofs.

| Hypothesis | Required input | Used for |
|---|---|---|
| GroundRules | Ground diagonal closure, recursion on coded relations, predecessor listing and projection closure, the ground request relation and a language coding decision sets | Histories and dense decisions for the positive witness |
| P.Thinning old | For one name and one starting condition, a stronger condition fixes a constant bit on an infinite old subset of any given infinite old set | Eligibility of the positive levels |
| PerRecipe | For each finite description t, a stage j after its real inputs are available, transport of one seed at j and first-stage and tail forcing semantics for t | No internal ultrafilter extends the graph filter |

The last input has the order of quantifiers **∀ t ∃ j**. Here a description or Recipe is a finite expression built from real leaves, concatenation and slices at specified ordinals. The stage can depend on the entire expression, including its ordinals. No choice of a stage simultaneously interpreting all available expressions is needed. CofinalCuts.individual gives the implication from the stronger cofinal version. No converse is used.

## Entry points

| Declaration | What to inspect |
|---|---|
| ROYAL_COURT_REFLECTION | Find one transitive set containing an arbitrary finite list of class parameters and the power object of ω. |
| ROYAL_COURT_SAMPLE_DECODING | Recover the forward and inverse bits of an embedding on its graph using its values on eventually-zero inputs. |
| ROYAL_COURT_INTERNAL_CODES | Construct the base, restricted order, layer catalog and obstruction filter codes in the expanded hierarchy. |
| TACHTSIS_WOB_R5_POSITIVE | Obtain ObjectWob using ground closure and thinning. |
| TACHTSIS_WOB_R5_NEGATIVE | Obtain an obstruction using cofinal interpretations. The weaker input is handled separately by obstruction_per_recipe. |
| TACHTSIS_WOB_R5_CLASS | Combine the positive and uniform negative arguments before passage to a set. |
| TACHTSIS_WOB_R5_REDUCTION | Pass both witnesses to one transitive set under PerRecipe. |
| TACHTSIS_WOB_R5_UNIFORM | Specialize to cofinally many stages interpreting all available descriptions. |
| TACHTSIS_WOB_R5_FRONTS | Replace target thinning by front hypotheses and a transfer of readings from the source order. |

## How the eight obligations fit together

**S01 · Hierarchy and reflection.** Hierarchy starts at the power set of ω. At an ordinal stage it also includes each subset of an earlier level definable over that level by a finite formula with parameters from it. The language includes equality, membership, Boolean operations, existential quantification, environment rearrangements and fixed predicates E. Sat changes its quantified domain while keeping E fixed. There is no truth predicate for the whole evolving hierarchy in the chosen language.

WitnessLevels bounds the least stages witnessing existential formulas for all finite environments from one level. The formulas and these environments have a small index type. Iterate the bound ω times. A finite list from the limit already occurs at a finite step. Reflection then proves agreement at the limit by formula induction. Schemas treats separation, replacement, internal powers and the other semantic laws. ReflectSets and SetModel transfer them to a transitive set. In particular uniqueness for replacement is checked by reflecting the existence of a distinct witness. TransferObjects carries the four original witnesses down. An extending ultrafilter in the smaller domain would already be one in the larger domain.

**Metatheoretic limit.** This construction uses Mathlib ZFSet.{0} and the surrounding Lean universes. Simultaneous reflection for this whole small syntax uses that external setting. Ordinary finite-formula reflection in ZF alone does not supply that step. ZFLaws is a semantic record for the displayed syntax. Translation to a standard syntactic theory and a relative consistency proof over ZF remain separate tasks.

**S02–S03 · One sequence for the two constructions.** GroundSchedule codes each name and condition separately and pairs their rows to cover all requests. GroundRules.derived recovers the canonical histories and decision sets. TapeWorld reads each real from countably many coordinates. Finite rectangles and old approximations transfer the announced digits, while passage to open hulls gives the required dense meetings. The same sequence supplies a bound for the real leaves of any finite description. earlierCode records each prior branch with an occupancy bit and comparison bits. Reading coverage, boundedness, genericity, approximation and ground forcing soundness are still fields of the input.

**S04 and S08 · Internal codes.** Vocabulary and DerivedCodes use three varying predicates for the scheduled row graph, the old comparison and the records of the matching maps on eventually-zero inputs. The language also contains fixed tests for a projected row and a table witness. One real packs its arity and tape. Definable separation and projection then yield the base and its restricted order. SeedCatalog reconstructs the exact layer codes from the records using projections and complements. Catalog recovers the edge filter. This argument makes the dependence on the three named predicates explicit. Merely sharing all individual reals would give no such family-membership conclusion.

**S05–S06 · Reading the matched points.** SectionBits and MapTraces recover a continuous injection and its inverse on the range. If no finite window decided a given output bit, compactness would give a second value in a singleton section. Dense eventually-zero traces specify the cylinders meeting the graph. SampleHull compares the classes generated by adjoining the original and transformed branches under these decoding operations. TransportSeed pulls dense tests back to the original seed. The resulting equality of generated classes still needs an identification with the actual intermediate extensions.

**S07 · Which forcing statement is needed.** TermNames derives a finite expression for each internal object by induction through the levels. Thus a putative extending ultrafilter U supplies a particular query asking whether the positive tests at a vertex belong to U. TailMove uses moves preserving the positive assertion and compatibility with an arbitrary condition. A single positive condition then yields density, and generic evaluation gives truth. The first-stage forcing data give a smaller listed body on which all designated samples have a positive answer whenever a positive sample exists. Otherwise all samples of the starting body are negative. Either case contradicts the matched pair.

The declaration late_failure in OneClock gives a diagnostic. Any internal extension supplies a single query for which, at every sufficiently late stage, every candidate seed transport fails to carry the required TermForcing data. PerRecipe uses one suitable stage for each expression to exclude such an extension.

## Remaining model problem

The intended outer model W is a countable-support Sacks iteration over L of length ω₁, with candidate inner model L(ℝ) of W. The r5 hierarchy is an auxiliary construction with named predicates. No identification with that L(ℝ) is proved. For the proposed interpretation, construct the old codes and readings, realize the ground rules and thinning, and verify that the interpreted predicates are available and invariant under the tail moves used for the queries. In particular the family of matching records ranges over real parameters, including new reals. A computation from any one trace does not show that the full family is definable or invariant. These checks must all hold in the same model.

The forcing references below motivate the separate hypotheses. For the tail argument see also [Schilhan, Maximal sets without choice, Lemma 2.7(3)](https://arxiv.org/abs/2208.00923). A theorem for a fixed ground parameter requires justification before it can be applied to predicates varying with the generic extension.

## Reading the earlier work

Spine.FourthReduction retains the r4 conditional reduction, the local and front variants, the tree construction and the finite seed tests. The earlier entry modules are Spine.FirstReduction, Spine.SecondReduction and Spine.ThirdReduction. The following sections describe that common construction.

## Retained construction of the graph

1. **List previous paths.** Each finite oriented word in earlier matchings has a closed graph with at most one output per input. The empty word gives equality. Compactness makes the projection used for composing closed relations closed. Together these words cover exactly connectivity in the earlier graph.
2. **Shrink cylinders.** Pull the path relations back through the next embedding. For a fixed first coordinate, at most one second coordinate is forbidden by a given word. A binary cylinder contains two distinct points. Choose a missing pair and shrink both cylinders around it using closedness.
3. **Build a Cantor copy.** At level n, handle all ordered pairs of distinct input words of length n and all path codes below n. Each refinement preserves prior exclusions. The construction selects a least successful natural code at each level. The nested output cylinders determine a continuous map. Distinct inputs eventually separate and avoid every path, including equality, so the map is injective.
4. **Insert the matching.** Prepend opposite bits to a common input z and apply the new embedding. The two images lie in disjoint compact sets in the listed body. Their matching is closed. No two distinct new endpoints belong to one earlier component. Well-founded recursion repeats this construction. The ranked forest argument from the earlier modules gives finite two-colorability.

This is a direct proof strategy for the closed functional case of the Mycielski perfect-set argument. It assumes neither a matching nor a global choice of points from components. The least-code predicate can quantify over reals. The source does not establish an effective construction from an arbitrary tree index.

## Two forms of the arithmetic test

Fix a fiber and layer i. A job m codes two endpoint sides, a finite oriented path through predecessors and a separating bit. Invalid encodings pass. For a valid job, width d must include that bit. A conflict at width d is a pair of distinguishable endpoints joined by the prescribed path when consecutive vertices need only agree on their first d bits.

| Available input | Per-layer test | Relative upper bound |
|---|---|---|
| Exact finite projection tables and the predecessor listing | ∀ m ∃ d, widthOK i m d | Π⁰₂ |
| Bits of the paired endpoint maps on eventually-zero inputs and the listing | ∀ m ∃ d ∀ n, widthOK on the first n inputs at i, m, d | Π⁰₃ |

Here the indicated inputs must be effective or supplied as oracles, including access to the named predecessor rows. These are bounds on two presentations of the local test. There is no completeness claim, strict lower bound or arithmetical classification of the full choice implication.

**Why a finite cutoff exists.** Each pair of d-bit words realized by a continuous pair of maps has an open nonempty preimage. Some eventually-zero input lies in it. There are finitely many such pairs. Taking the maximum of finitely many witness indices plus one suffices. TreeBook.cutoff uses a least witness for exactness. Observing no change for a long time does not certify exactness.

**Why the cutoff can be omitted from the test.** On smaller tables each conflict persists in the exact tables. Conversely, for a fixed path and width only finitely many rows matter. Some common sample size covers their exact tables. Consequently one width works on the exact tables precisely when that same width works for every finite initial sample size. The order of ∃ d and ∀ n matters. The source statements are TreeBook.covers_iff_seeds, TreeBook.row_exists, TreeBook.width_all_iff and TreeBook.uniform_width.

## A concrete check

CylinderExample lists all basic binary cylinders by prepending each possible finite word. Every such cylinder contains an edge, so a nonempty open positive color set contains both ends of an edge. The empty positive set also fails. This rules out a continuous map to the discrete two-point space that cuts every edge. The example alone leaves arbitrary colorings and arbitrary ultrafilter extensions possible.

## Earlier r4 variant using BookCapture

The stage for a fiber a and seed z uses the listed bodies and the two images of z at every index. Its field named generic designates just those points. Actual forcing genericity and equality of intermediate extensions require a proof for the intended interpretation.

BookCapture encodes membership in the sets of positive tests using a formula, ordinal parameters and finitely many real parameters. A common support bound allows a single stage to handle the query. A first-stage decision, homogeneous tail and generic evaluation give the local positive reading on sampled points. If a positive sample occurs, a smaller listed body has only positive samples. Otherwise the starting body has only negative samples. In either case its designated pair has equal colors, contradicting the coloring given by any internal extending ultrafilter.

For class membership, each closed layer is coded by the finite cylinders that meet it. Compactness recovers the layer from that code. A projection recovers the graph from the catalog of all the layer codes, and another recovers the edge filter. **The projection route needs the whole catalog in M.** Sharing individual reals does not imply membership of the family. The local variant instead assumes the filter code directly.

## Building the positive witness

The construction uses a schedule covering every pair of a real name and a starting condition. At a stage, take an infinite old set almost contained in the earlier levels. Single-name thinning gives an infinite old subset on which a stronger condition fixes one common bit of this name. The chosen level is the least eligible old set in the ground order. Only its existence requires the preceding diagonal calculation.

The diagonal uses a listing of the predecessors, with empty slots interpreted as ℕ. For each n take the least integer at least n in the first n+1 sets. The set of these integers is infinite. An integer arising from a stage before m is at most the least eligible integer at stage m. This gives a finite bound on the exceptions to containment in row m.

The code distinguishes the ground calculation, where all reals are old, from the extension. Across models it requires an old code for each canonical predecessor array and closure under one diagonal operation on coded arrays. It never needs a diagonal for an arbitrary new sequence of old sets. Availability of the required old codes still needs proof.

For each name a, conditions making a constant decision on some level form a dense set by the schedule. Assuming that set is coded and the generic meets it, soundness gives

    ∀ t ⊆ ℕ, ∃ i, T i ⊆ t  or  T i ⊆ ℕ ∖ t.

This is exact containment. Apply it to the intersection of two levels. If some third level were disjoint from that intersection, a level at the maximum of the three indices would be infinite and almost contained in the empty set. Consequently the range of T is directed and is itself a base. The r3 route dispenses with a previous ultrafilter, its preservation and the extra tail sets in the r2 construction.

### What the forcing hypotheses mean

- DigitOrder.Thinning concerns one old infinite set, one name and one starting condition. DigitInterpretation requires the selected names to represent all ambient reals and the designated generic to meet coded dense sets. Neither requirement follows from a bare cardinality bound.
- LevelColor supplies the implication from a fusion reading and a monochromatic level refinement to thinning. The final refinement must force the common digit. The level partition theorem and construction of the reading are external.
- Pullback uses a finite rectangle determining each output bit. A source decision is first checked on ground branches using realizations of finite prefixes. Approximation transfers it to current branches. A preimage condition then transfers the decisions on an entire set to the target order. Supplying these charts for the iteration remains external.

The literature guide is V. Fischer and L. Schembecker, [Universally Sacks-indestructible combinatorial families of reals](https://arxiv.org/abs/2312.10000). In that version Lemma 4.39 concerns the countable product. Corollaries 4.40–4.41 give the ultrafilter application. Lemma 2.16 and the proof of Theorem 3.5 motivate the separate reading and preimage assumptions. The abstract Lean implications here do not formalize these published forcing theorems.

## Source editions and baseline

Modules.tsv lists the source files in dependency order. All 53 r4 module bodies are retained, with the old main module in Spine.FourthReduction. The standalone edition concatenates the same module bodies with one Mathlib import. Use one edition per build. The baseline is Lean 4.33.0 and Mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d. The source checks concern imports, declarations, delimiters, blocked placeholders, archive integrity and equality of the two editions. They cannot detect all type errors.

## Further references

- J. Schilhan, [Tree forcing and definable maximal independent sets in hypergraphs](https://arxiv.org/abs/2009.06445), §2, on continuous reading in iterations.
- J. Schilhan, [Maximal sets without choice](https://doi.org/10.1016/j.apal.2025.103694), Lemmas 2.4 and 2.7(3), for the support and homogeneity arguments.
- S. Geschke and S. Quickert, [On Sacks Forcing and the Sacks Property](https://www.math.uni-hamburg.de/home/geschke/papers/OnSacks_main.pdf), Lemma 29, and J. Zapletal, [Preserving P-points in definable forcing](https://www.impan.pl/shop/publication/transaction/download/product/88976), §1, for the alternative preservation route retained from r2.

These works supply context and candidate inputs. The joint realization for the Tachtsis implication remains open here.
