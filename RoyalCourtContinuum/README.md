# Royal Court continuum function recovery

PreLean r2 · 28 December 2026 · Native verification pending

The package studies the whole ordered set of Royal Court symmetry classes on
each infinite coordinate type. Import `RoyalCourtContinuum.main` and open
`RoyalCourtContinuum`. The main declaration is

```lean
theorem ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY (α : Type u) [Infinite α] :
    IsGreatest (coneSizes (Court α)) ((2 : Cardinal.{u}) ^ #α)
```

Here `coneSizes P` is the range of the function sending a point of the
partial order P to the cardinality of its principal lower set. Write
κ = |α| and Rκ = Court α. The assertion gives an upper bound on every
cone and a witness attaining it.

**max { |↓x|  ∣  x ∈ Rκ } = 2^κ**

The candidate uses ordinary classical Mathlib. It takes no CH, GCH,
regularity, marker supply or history supply hypothesis. The universe
parameter is arbitrary. Each instance quantifies over the infinite cardinals
in that universe. The indexed family of orders determines the continuum
function in the ambient model. This does not select its values independently
of the model.

## Entry points

All names in the table have the prefix `ROYAL_COURT_`. In the chain
formulas, ord(μ) is the initial ordinal of a cardinal μ.

| Endpoint | Claim |
| --- | --- |
| CONTINUUM_FUNCTION_RECOVERY | The largest principal lower set has size 2^κ. |
| RECOVERY_AT | Same maximum on the representative type κ.out for every κ ≥ ℵ₀. |
| CONTINUUM_FUNCTION_EQ | The function defined by taking suprema of cone sizes equals κ ↦ 2^κ on all infinite cardinals. |
| BOUNDED_IFF | A set of classes has a common upper bound exactly when its size is at most 2^κ. |
| LEAST_UNBOUNDED | The smallest unbounded family has size (2^κ)⁺. |
| CARDINALITY and COFINALITY | Both the number of classes and the cofinality of the order equal 2^(2^κ). |
| CHAIN_SPECTRUM | An ordinal embeds exactly when it is at most ord((2^κ)⁺). |
| SUCCESSOR_CHAIN_IFF and CHAIN_RECOVERY | ord(μ) + 1 embeds exactly when μ ≤ 2^κ. The greatest such μ is 2^κ. |
| DOUBLE_SUCCESSOR_CHAIN | ord(κ⁺⁺) embeds. |
| GCH_AT and GCH | Local GCH is equivalent to omission of ord(κ⁺⁺) + 1. The universal statement quantifies over all infinite carriers. |
| EMBEDDING_BOUND and ISOMORPHISM_INVARIANT | A Court order embedding forces the corresponding inequality of continuum values. An isomorphism forces equality. |
| RECOVERY_INSIDE | A coordinate inclusion identifies a downward closed copy in a larger Court. Ambient cone sizes on that copy recover the smaller continuum value. |

## Proof structure

1. **Color and Court.** A coloring is a normalized bit on the full power
   set. It preserves the rule that at each coordinate a legal triple has
   both bit values. The large sets form a Mathlib ultrafilter. Readout gives
   the inverse correspondence. The order compares colors by preimages of
   subsets along a single coordinate map, then passes to mutual comparison
   classes. On ultrafilters this is the Rudin–Keisler order.
2. **Fixed and Symmetry.** Finite windows give two binary tests separating
   the endpoints of every moved edge within the window. An ultrafilter
   concentrating on windows containing any prescribed finite set yields
   fixed-point rigidity. For two distinct mutually reducible ultrafilters,
   a separating set provides disjoint pairs, so a partial matching extends
   to a permutation. This identifies the quotient with permutation orbits.
3. **Coordinates and Realization.** A finite window separates finitely many
   distinct subsets. A finite table prescribes values for their traces.
   There are κ possible records. Decoding the records gives 2^κ maps
   from α to itself that can realize any finite prescription. An ultrafilter
   on finite tests realizes arbitrary ultrafilter marginals simultaneously.
   Two different principal marginals already encode 2^(2^κ) possibilities.
4. **Bounds and main.** A lower cone is covered by the κ^κ = 2^κ
   self-maps. A cofinal family together with those maps must cover every
   ultrafilter. Cantor's inequality forces the family to have size at least
   2^(2^κ). Choose 2^κ distinct classes. Simultaneous realization puts all
   of them in one cone, proving attainment.
5. **Chains.** The cofinality bound gives a strict upper bound for
   each family of size at most 2^κ. Well-founded recursion therefore
   works through ord((2^κ)⁺). One more point would have too many predecessors.
6. **Support.** All coordinate injections between the same two carriers
   induce the same order embedding. Its image consists of representatives
   concentrating on some set of size at most that of the smaller carrier.
   This describes the marked suborders used in RECOVERY_INSIDE.

## Native review

The project pins Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.
The root module is `RoyalCourtContinuum`. The separate review target is
`+RoyalCourtContinuum.Review:leanArts`. It includes 13 examples, 7 checks,
6 definition prints and 27 axiom reports. Examples specialize to ℕ and
ℵω and test both sides of the successor threshold. The standalone source
contains the proof modules in import order and omits the review commands.

The [r1 review](https://github.com/randogelist/test/actions/runs/52328399933/job/161840977090)
failed during elaboration in Fixed and Realization. Revision r2 specifies
the finite-set filter and the universe of the cardinal base in each power.
It also uses the explicit order-embedding composition. The package generalizes the
countable coordinate order directly and does not import RoyalCourtHistory.
The countable example tests CH in the whole Court. The analogous assertion
inside every exact history at a general cardinal would require a further
history theorem.
