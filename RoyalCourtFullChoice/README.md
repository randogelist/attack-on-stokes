# Royal Court and full indexed graph choice

PreLean r1 · 27 December 2026 · Lean 4.33.0 · Source only

The proposed equivalence applies to families of arbitrary cardinality in a given universe. A red word is an ordered pair of disjoint predicates with nonempty union. Every nonempty family of red words has a point that is positive somewhere and negative nowhere. Reversing a legal word reverses its color.

## Entry point

The entry module is `RoyalCourtFullChoice.main`. All results live in `RoyalCourt.FullChoice`. The library root imports that module. The only external import is `Init`, and the toolchain is pinned in `lean-toolchain`.

| Declaration | Statement |
| --- | --- |
| `indexedChoice_iff_signedCourtColoring` | Indexed graph choice is equivalent to a coloring whose red pairs are all legal signed words. |
| `indexedChoice_iff_courtColoring` | The same equivalence holds for the earlier predicate that allows extra red pairs. |
| `indexedChoice_iff_wellOrdering` | Indexed graph choice is equivalent to a strict total order with a least point in every inhabited subset on every carrier. |
| `signedOrderCorrespondence` | On a fixed carrier, the order and exact coloring formulas are mutual inverses. |

## Meaning of choice

For any types `I` and `X` in the same arbitrary universe and any inhabited family `A : I → X → Prop`, a graph `G : I → X → Prop` must select exactly one member of each fiber. This is the set-theoretic graph formulation. In ZF take the ambient set to be the union of the family. The graph formulation does not assert an operation extracting Lean data from an existential proof. A formal model of the ZF axioms is outside the scope of these sources.

## Proof structure

1. **Indexed** passes between indexed families and the selector graph on all inhabited subsets of a carrier, using proof irrelevance.
2. **Tower** closes predicates under adjoining the selected point of the complement and under arbitrary unions. Comparing cuts supplies a first point of every inhabited subset.
3. **Coloring** builds the red family from an order, recovers first points from the red-family rule, and describes the graph of minimal points.
4. **Logic** derives excluded middle from a selector and independently from a first-point relation on a lifted two-point type. **Bridges** supplies the result of the appropriate derivation to each direction of the earlier proof. The explicit-logic variant remains available as `indexedChoice_iff_courtColoring_with_em`.
5. **Classification** rules out simultaneous opposite colors and discards overlapping pairs. **Ordering** establishes irreflexivity, transitivity and totality. **Correspondence** proves both inverse identities using function and proposition extensionality.

## Verification status

Prepared for an authorized native worker. Only static source and packaging checks have been performed. No Lean elaboration, kernel result or worker run is claimed. The standalone file is an alternative presentation of the same declarations. Keep it separate from the split modules to avoid duplicate declarations.
