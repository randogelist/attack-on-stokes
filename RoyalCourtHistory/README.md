# RoyalCourtHistory · PreLean r1

Candidate source for the full-history order embedding in revision 9 of
`ROYAL_COURT_GALOIS_ULTRAFILTER_ISOMORPHISM_B-TIER.txt` (BX93–BX98 and the
corresponding BX104 conclusion). No native build, kernel check or CI receipt
accompanies this source.

## What the isomorphism says

The binary cube is represented by predicates on the natural numbers. A
normalized coloring sends the zero predicate to false and preserves triples
that see both bits in every coordinate. Repeated entries are allowed.
`normalizedColorEquiv` identifies such colorings with ultrafilters in
predicate form. `color_up_to_flip` handles the other orientation.

Write `x ≤ y` if a map of the naturals sends a representative of y to a
representative of x. The order uses all maps. The equivalence relation is
mutual reducibility. `orbit_iff_permutation` and `color_orbit_iff` identify
equality of classes with coordinate permutations.

| Declaration | Scope |
| --- | --- |
| `courtOrderIso` | Order isomorphism between the full normalized coloring quotient and the full Rudin–Keisler quotient. |
| `ROYAL_COURT_HISTORY_ORDER_ISOMORPHISM` | Both quotients are order-isomorphic to a cofinal subset of an infinite exact history, given one weak P point. |
| `ROYAL_COURT_SYMMETRY_CARDINAL` | The coloring quotient has cardinality 2^(2^ℵ₀), given the marker family. |
| `ROYAL_COURT_HISTORY_CARDINAL` | The same cardinality holds for the entire infinite history, given that family. |

The subset in the second row is the range of an order embedding. No argument
here identifies that range with the entire history or makes the embedding
multiplicative.

## Inputs still to formalize

The definitions are in the namespace `RoyalCourtHistory`. The inputs below
are arguments to the relevant theorems. A later axiom report alone cannot
establish their existence.

- **BX40.** The single-copy theorem takes one `WeakP L`. The family theorems
  take `Markers`, a family of pairwise RK-incomparable free weak P points
  indexed by `Set (Set ℕ)`. Only `ROYAL_COURT_COPIES_ABOVE` uses the stronger
  `MarkerSupply`, which provides these markers strictly above a specified
  set of at most continuum many bounds.
- **BX70.** The general embedding takes `(InHistory p).Infinite`.
  `ROYAL_COURT_OMEGA_ONE_COPIES` uses `HistorySupply I` to obtain it for
  coherent histories on a small well-order of cofinality ℵ₁.
  `Realizes p x` means that p lists exactly the proper right factors of x.

The candidate derives the growing sequence from the infinite set of
realizations. The construction uses no CH premise. The alternative
construction of BX99–BX103, the real-valued encoding and the field arithmetic
lie outside this package.

## Proof map

| Source in `RoyalCourtHistory/Spine` | Role |
| --- | --- |
| Point, Color, Classes, Symmetry | Predicate ultrafilters, normalized colors, products, quotients and permutations. |
| Fixed, Diagonal, Compare | Fixed points almost everywhere, free-row diagonalization, right cancellation and comparison of sums. |
| Cuts, Suffix, History | Comparable suffixes, the proper-suffix criterion, history preservation and the increasing sequence. |
| Embedding, Copies, Spectrum | Comparison in and across images, common retraction on their union, order isomorphisms and cardinal bounds. |
| Descent | `label_descent` gives the induced map on the first two labels, unique modulo the source outer ultrafilter. |
| Sequences, Avoid | `smaller_upper` and `sequence_counterexample` explain the limits of sequence comparison. |

The map in `ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING` sends x to the
disjoint L-sum of the products x·bₙ. Every image strictly dominates its
input. `ROYAL_COURT_HISTORY_IFF_INFINITE` gives the converse criterion.
`ROYAL_COURT_DISJOINT_COFINAL_COPIES` gives disjoint images with a common
strictly monotone retraction on their union. For
`ROYAL_COURT_SEQUENCE_COMPARISON`, only the sequence on the smaller side
must be nondecreasing.

## Native review

- Entry point — `RoyalCourtHistory.main`. The root module imports it.
- Review module — `RoyalCourtHistory.Review`. It requests theorem types,
  input definitions and axiom reports for the main results and key lemmas.
- Source baseline — the RoyalCourtChoice Lean and dependency pins,
  Lean `v4.33.0` and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
- The standalone companion concatenates the dependencies of the entry point
  in import order and imports Mathlib once. It omits the review commands.
  Use the modular project or the standalone source separately.
