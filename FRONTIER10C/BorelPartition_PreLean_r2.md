# Borel partitions at ℵ_ω · PreLean r2

## Scope

This source overlay adds `FRONTIER10C.BorelPartition.main` to the existing `FRONTIER10C` package. The root declaration is `FRONTIER10C.BorelPartition.main : FRONTIER10C.BorelPartition.T01_T02`. It has no additional hypotheses. The archive follows the repository root layout and leaves the existing default target and package files untouched.

| Item | Value |
|---|---|
| Source base inspected | [randogelist/attack-on-stokes · main](https://github.com/randogelist/attack-on-stokes/tree/02825ca0b1abc34f1e21f8b94a31340b05023ecc/FRONTIER10C) |
| Module target | `+FRONTIER10C.BorelPartition.main:leanArts` |
| Lean | `leanprover/lean4:v4.33.0` |
| Mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| Status | Prepared source only. No submission, compiler result or kernel verification. |

The combined Lean file and its plain-text copy are alternatives to this module tree. Keep them out of the same import graph to avoid redeclaring the endpoints.

## Exact conclusions

For a discrete alphabet I of size ℵ_ω, write X = I^ℕ with the product topology. Borel sets are defined using that topology. A countable-alphabet set is contained in A^ℕ for some countable subset A of I.

* **T01** states that every Borel E ⊆ X satisfies exactly one alternative. It admits a disjoint partition into at most ℵ_ω Borel countable-alphabet sets, or it contains the range of a closed embedding of X into X.
* **T02** states that if every fiber of a coloring X → I is Borel, some fiber contains the range of a closed embedding of X into X. Arbitrary unions of color classes need no regularity.

## Proof structure

1. **Partitions, Diagonal, Bounded.** At each finite aleph, bound a sequence by the least symbol above its downward closure in a suitable well-order. Mutual cofinality characterizes equality of cuts by countable Borel tests. Descend through the finite alephs. Separately, group an I × I family of countable alphabets into countably many blocks smaller than I and avoid one block per coordinate.
2. **Graph.** Group cylinders inside an open set by length to obtain countably many clopen sets. Induct on the generated sigma algebra with simultaneous codes for a set and its complement. The graph over the set is closed and the witness coordinates have Borel fibers.
3. **Slices, Refinement.** Split points by the first failure of a coordinate test. If a Borel set has no small partition, then for every finite n some coordinate has at least ℵ_n fibers without small partitions. The coordinate may depend on n. First split into countably many branches, then split branch n into ℵ_n children.
4. **Fusion.** At stage k fix only input coordinate k and witness coordinate k. Nesting preserves both values thereafter. The limit belongs to the closed graph. A continuous decoder on all of X is a left inverse, so the resulting embedding has ambient closed range. The earlier full-prefix interface follows by specialization.
5. **Pullback, Cover, main.** A pullback of a countable-alphabet piece under a closed embedding has a countable alphabet. Apply diagonal avoidance once to exclude simultaneous alternatives and again to a family of partitions of the color classes.

## Additional consequences

* `small_iff_countableAlphabet_cover` gives the equivalence for Borel E between a small partition and an I-indexed cover by arbitrary countable-alphabet sets. The pieces of the resulting partition need not refine that particular cover.
* `cover_on_closedCopy` gives a closed copy in E ∩ Uᵢ for some i whenever E contains a closed copy and the Borel sets Uᵢ cover E. This statement allows E itself to be non-Borel.

## Static review

The statement module matches the frozen endpoint file byte for byte. All 34 previous public declaration signatures were retained after removing comments and whitespace. The entry module reaches all ten Spine files. The combined source has the same declaration bodies as the modules in dependency order. A text scan found no proof placeholders or added axioms. The remaining check is native elaboration and kernel verification of the full import graph.
