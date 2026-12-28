# RoyalCourtHistory · BX40 and BX70 · PreLean r2

This extension gives candidate proofs of the two supply statements used in
RoyalCourtHistory r1. The original Lean files, package configuration,
toolchain and dependency manifest are unchanged. The new proofs have had
static source checks only. They await elaboration and native kernel checks.

## What r2 adds

For a coherent history indexed by a linear order of cofinality ℵ₁,
the new statement on symmetry classes is

```lean
theorem ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING_ZFC
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → CourtClasses)
    (hs : CourtCoherent s) (B : Set CourtClasses) :
    CourtCopiesAbove (Set.range s) B ↔ #B ≤ 𝔠
```

The left side asks for 2^𝔠 disjoint cofinal copies of the symmetry order
within the prescribed history. Every output strictly exceeds its input
and every member of B. A single strictly monotone map on the union of
the copies recovers the input. The definition of `CourtProper` uses the
earlier order isomorphism to specify the right factors.

For necessity, one output bounds B. Every element below it arises by
a map of the natural numbers, so the lower cone has size at most 𝔠.
For sufficiency, BX70 supplies infinitely many exact realizations. BX40
places all markers above B. The earlier order embeddings then transport
to the symmetry classes together with their common inverse on the union.
A well-ordered cofinal sequence suffices internally. There is no
`WellFoundedLT I` input in the revised conclusion.

## Review entry point

The native target is `+RoyalCourtHistory.SupplyReview:leanArts`. It requests
24 theorem types, 12 definitions and 46 axiom reports. Two examples test
the original interfaces. Two more test the empty family and the family
of all symmetry classes. The original `RoyalCourtHistory.Review` target
covers the earlier development only.

Import `RoyalCourtHistory.SymmetryCopies` for the statement above,
`RoyalCourtHistory.Supply.Sharp` for the antichain criteria and the
arbitrary-history criterion, or `RoyalCourtHistory.Supply.Consequences`
for the chain, cofinality and finite-to-one results. The three modules
can be reviewed independently after their common prerequisites.

| New declaration in `RoyalCourtHistory` | Claim targeted |
| --- | --- |
| `BX40 : MarkerSupply` | Above any family of at most continuum many RK types there are 2^𝔠 pairwise incomparable free weak P points, strictly above every bound. |
| `BX70_antichain` | For a coherent history indexed by a linear order of cofinality ℵ₁ there are 2^𝔠 pairwise incomparable exact realizations above any such family of bounds. |
| `BX70 I : HistorySupply I` | The exact-history set is infinite under the original hypotheses. |
| `ROYAL_COURT_SYMMETRY_CARDINAL_ZFC` | The symmetry quotient has cardinality 2^𝔠. |
| `ROYAL_COURT_OMEGA_ONE_ORDER_ISOMORPHISM` | A cofinal subset of the exact-history set is order-isomorphic to both the full RK quotient and the normalized coloring quotient. |
| `ROYAL_COURT_OMEGA_ONE_COPIES_ABOVE` | There are 2^𝔠 disjoint cofinal copies above the prescribed bounds, with a common strictly monotone retraction on their union. |
| `ROYAL_COURT_OMEGA_ONE_COPIES_ZFC` | Disjoint copies with a common inverse for any coherent linear order of cofinality ℵ₁. |
| `Supply.BX40_antichain_iff` | A 2^𝔠-element antichain of weak P types strictly above B exists exactly when B has size at most 𝔠. |
| `Supply.BX70_antichain_iff` | The same criterion holds for an antichain in the exact history of a coherent sequence of cofinality ℵ₁. |
| `ROYAL_COURT_COPIES_ABOVE_IFF` | For an arbitrary history p, disjoint cofinal copies above B with a common inverse exist exactly when p has infinitely many realizations and B has size at most 𝔠. |

Here 𝔠 is 2^ℵ₀. RK denotes the Rudin–Keisler order. A history is exact
when the listed types are precisely the proper right factors. Coherence
requires this at every earlier cut. The ℵ₁ results retain the coherence and cofinality hypotheses. The order isomorphism concerns the
specified cofinal subset. Equality of that subset with the whole history
and preservation of multiplication are outside the claim.

## Proof map

All the following modules are in `RoyalCourtHistory/Supply`.

| Modules | Argument |
| --- | --- |
| Matrix, Core, Start | Encode finite choices by tables of binary prefixes. Take a limit over finite requirements and impose the prescribed projections. |
| Reserve, Witness, Separate | Track the size of the used indices and families of tests. Select one obstruction per finite support. Separate all labels crossing one membership bit for each map. |
| SeqStep, Relative | Linked columns separate a countable family of other points whose component projections are free. The identity projection gives the usual weak P condition. |
| Recursion, Construction | At stage i, bound resources by the maximum of ℵ₀ and the cardinality of the preceding stages. This avoids a regularity assumption on 𝔠 and uses no continuum hypothesis. |
| Thin, Forest | Choose a cofinal sequence with countable predecessor sets. In each component, select parents so that every earlier stage is eventually an ancestor. |
| Block, Hulls, Global | Build disjoint rows of the required types. Lift each free component ultrafilter to every stage simultaneously. Each point with principal projection belongs to at most countably many stage hulls. |
| Extraction, Exact | Extract rows for a proposed extra right factor. One stage above the countable union of the principal rows' stage sets excludes all those rows at once. Relative separation excludes the remaining rows. |
| FiniteProjection, Bounds, Chains, Consequences | A common finite-to-one surjection for single free lower bounds, boundedness and cofinality, longest well-ordered increasing chains, and the obstruction to ordinary weak P separation for exact realizations. |

The argument in Exact shortens BX69 of the r9 notes. It needs one stage
for each extracted sequence of rows. It never intersects uncountably many
large sets of row indices.

## Source and evidence

- The paper reference is revision 9 of
  `ROYAL_COURT_GALOIS_ULTRAFILTER_ISOMORPHISM_B-TIER.txt`, BX40 and BX68–BX70.
- The [original source](https://github.com/randogelist/attack-on-stokes/tree/df6b9eaaa1ae5ab1a17fc951378c8449a0326daa/RoyalCourtHistory)
  and its [native review](https://github.com/randogelist/test/actions/runs/52240351706/job/161548284946)
  predate these additions. Their result applies only to the baseline.
- The project pins Lean v4.33.0 and Mathlib
  `db584cd6d46c92f209a44c0f1c829460d327499d`.
- The standalone companion combines 42 source modules in import order and
  imports Mathlib once. It omits the review commands. Use it separately
  from the modular project to avoid duplicate declarations.
