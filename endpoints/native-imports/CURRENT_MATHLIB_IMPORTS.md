# Current Mathlib direct-import register — N08

Source revision: `3e9d7fbcdef5ade899282951884ff416e8c594af` (main).
Observed provider: `286f544daf68c3dbb0aba5f3493f105d92157d78` (unchanged).
Status: **STATIC_SOURCE_INVENTORY; PARTIAL_REPOSITORY_COVERAGE**.

[Exact caller list](current-mathlib-direct.tsv) is the refreshed register for
`B-Tier-Lean-Tree-Mirror/` and `Spine/` (including lateral D1 transfer).
It supersedes the older register for this scope only. It is not a native
compiler result, an axiom audit, or a proof of independence from Mathlib.

## Current source state

| Measure | Baseline | N01 source | N02 source | N03 source | N04 source | N05 source | N06 source | N07 source | N08 source |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean files in scoped directories | 89 | 90 | 90 | 90 | 91 | 94 | 97 | 100 | 101 |
| Distinct direct Mathlib names | 50 | 47 | 43 | 45 | 44 | 47 | 47 | 47 | 47 |
| Direct caller/import pairs | 63 | 57 | 52 | 52 | 52 | 55 | 56 | 56 | 55 |
| Names absent from the legacy direct register | 21 | 20 | 20 | 22 | 22 | 25 | 25 | 25 | 25 |
| Sites using names omitted by the legacy register | 22 | 21 | 21 | 23 | 24 | 27 | 28 | 28 | 27 |

The original scan is preserved at source revision
`2a6047e3ffe73936b763239b28dd243a1b407741`.
N01 changes four existing caller files and adds the Init-only FiniteTraceCore.
N02 changes three existing Spine files only. N03 narrows four B-Tier
foundation modules. N04 introduces an Init-only finite fold core, routes
finite-sum and finite-trace clients through native proofs, and replaces
Picard's specific-limits import by ordered-field topology. N05 separates
the countable-cover logic and actual outer-measure constructor from the
canonical measure compatibility facade. N06 extracts predicate sigma-algebra
logic and separates generic mass extension and ordinary measure mass from
null-measurable hulls. N07 isolates the null ideal and ordinary AE congruence. N08 routes live
measurable windows and certificate exhaustion through the specialized
continuity proof and isolates normalized outer-measure arithmetic.
The current register has
24 names / 30 sites under B-Tier,
25 names / 25 sites under Spine, and 2 common names.
GGH is counted physically once under Spine. Direct import-name counts
are not a monotone measure of transitive dependency size.
The scoped file count includes the concurrently added standalone
ATierableGlobalAudit module, whose header imports only the public aggregate.
It is not reachable from LocalImportsCheck and is not included in that
target's closure manifest. The audit was not executed.

## N01 removals (source only)

| Caller | Retired direct import |
| --- | --- |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/CappedTightness.lean` | `Mathlib.Tactic.Linarith` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/CappedTightness.lean` | `Mathlib.Tactic.Positivity` |
| `Spine/M02/HeatBudgetAdmission.lean` | `Mathlib.Tactic.Linarith` |
| `Spine/M04/DualGP.lean` | `Mathlib.Tactic.ByContra` |
| `Spine/M04/DualGP.lean` | `Mathlib.Tactic.Positivity` |
| `Spine/M04/DualGP.lean` | `Mathlib.Tactic.Abel` |

[Pending replacement ledger](pending-nativization.tsv). All six N01 sites are
REMOVED_SOURCE_UNVERIFIED. Do not mark `!=!` until a matching native work
check and caller-level replacement review. Three names disappear from
this scoped direct list: ByContra, Positivity and Abel. Linarith remains
directly imported by DualGP at N01; N02 removes that last explicit import. These modules may remain transitively loaded.

FiniteTraceCore depends only on IndexedSetCore and Lean Init. The original
FiniteTrace Set-facing signatures remain in the compatibility wrapper.
No native compilation or final certification has been performed.

The revised [static closure](../../B-Tier-Lean-Tree-Mirror/LOCAL_IMPORT_CLOSURE.json)
also incorporates the previously omitted ActionContinuation and
BoundedTuringComplexity modules. The public aggregate's recorded Mathlib
closure falls from 2,247 to 2,245 modules; Linarith remains transitive,
Positivity no longer appears in this aggregate's recorded graph.
The extended LocalImportsCheck closure still contains 2,336 Mathlib modules.
These are static graph results, not compiled-environment observations.

## N02 removals (source only)

| Caller | Retired direct import |
| --- | --- |
| `Spine/M06/ScalarDecay.lean` | `Mathlib.Tactic.FieldSimp` |
| `Spine/M04/DualGP.lean` | `Mathlib.Tactic.Linarith` |
| `Spine/M06/ScalarDecay.lean` | `Mathlib.Tactic.NormNum` |
| `Spine/M04/DualGP.lean` | `Mathlib.Tactic.Ring` |
| `Spine/M04/PeriodicStokesCutoff.lean` | `Mathlib.Tactic.Ring` |

DualGP replaces its arithmetic automation by multiplication monotonicity,
explicit normal-mass bounds and additive cancellation. PeriodicStokesCutoff
uses a square-expansion identity for the forced-mode cross term. ScalarDecay
replaces field_simp in its integrating-factor derivative coefficient; the
NormNum import was redundant at this caller. Eleven sites in total are
REMOVED_SOURCE_UNVERIFIED in the pending ledger.

There are no remaining direct Mathlib.Tactic imports in the inventoried
scope. This is not a Mathlib-free or tactic-free dependency closure:
GGH still reaches Linarith, Ring, FieldSimp and NormNum transitively in the
recorded pinned source graph. ScalarDecay retains arithmetic automation;
other consumers, including NormalFlow, FinitePacket and SpectralProvider,
also retain tactic calls. These must be addressed before cutting their
inherited tactic dependencies. N02 does not change the MMSM aggregate's
recorded Mathlib closure (2,245) or the extended closure (2,336).

## N03 foundation reductions (source only)

| Caller | Retired direct import |
| --- | --- |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/LimitCore.lean` | `Mathlib.Analysis.SpecificLimits.Basic` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/LimitCore.lean` | `Mathlib.Algebra.Field.GeomSum` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/SeriesCore.lean` | `Mathlib.Analysis.SpecificLimits.Basic` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer04/CompleteLatticeCore.lean` | `Mathlib.Order.CompleteLattice.Basic` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer04/ENNRealCore.lean` | `Mathlib.Data.ENNReal.Operations` |

| Caller | New lower-level direct import |
| --- | --- |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/LimitCore.lean` | `Mathlib.Algebra.BigOperators.Intervals` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/LimitCore.lean` | `Mathlib.Order.Filter.AtTopBot.Archimedean` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/LimitCore.lean` | `Mathlib.Topology.Algebra.Order.Field` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer04/CompleteLatticeCore.lean` | `Mathlib.Order.CompleteLattice.Defs` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer04/ENNRealCore.lean` | `Mathlib.Data.ENNReal.Basic` |

The exact finite geometric identity in LimitCore is derived by induction.
The four isolated modules now have the following source import closures,
computed from the pinned manifest with the changed source headers:

| Module | Previous Mathlib modules | N03 Mathlib modules | Reduction |
| --- | ---: | ---: | ---: |
| LimitCore | 1,392 | 1,055 | 337 |
| SeriesCore | 1,392 | 1,244 | 148 |
| CompleteLatticeCore | 208 | 197 | 11 |
| ENNRealCore | 657 | 654 | 3 |
| Public aggregate | 2,245 | 2,245 | 0 |
| LocalImportsCheck | 2,336 | 2,336 | 0 |

Counts of isolated closures overlap and cannot be summed as a global
reduction. SpecificLimits.Basic remains a direct dependency of Spine
Picard and is also loaded by other transitive routes. Canonical field,
order, topology, ENNReal and finite-set definitions remain Mathlib-based.
Comparison-only FiniteSum/LeafCompatibility and SetCompatibility retain
their upstream interfaces. None of the 16 cumulative source removals
is verified by a native compiler; the five narrower imports are not
evidence of Mathlib independence.

The refreshed manifest retains all 2,643 module entries and uses the
exact N03 source blob identities. These results are static only.

## N04 native finite folds, trace monotonicity and Picard tail (source only)

The new `NativeImports.SmallIdentities.FiniteFoldCore` imports only Init.
It implements an ordered fold over Fin n using explicit operation and
identity parameters. Six theorems establish zero/successor recursion,
congruence, preservation by maps, a pointwise zip law and constant-zero
folds. The existing `FiniteSum` module supplies canonical compatibility
via List.ofFn and routes its zero/successor sum proofs through this core.
The Finset/Fintype-facing compatibility layer still imports Mathlib.

`FiniteTraceCore` now supplies admission antitonicity, finite-budget
monotonicity and containment directly in the Init-only predicate core.
Both MMSM.Window and WindowContinuityReceiver reuse these proofs, with
their original public measure and trace statements unchanged.

`Spine.M02.Picard` replaces
`Mathlib.Analysis.SpecificLimits.Basic` with
`Mathlib.Topology.Algebra.Order.Field`. The proof derives the uniform
orbit bound B = dist(start, f start)/(1-k), applies the contraction n
times, and uses the resulting tail k^n B. The subunit power limit is
derived from unbounded inverse powers and the ordered-field limit theorem.

| Isolated root | Previous Mathlib modules | N04 Mathlib modules | Reduction |
| --- | ---: | ---: | ---: |
| Picard (union of its two Mathlib import closures) | 1,395 | 1,104 | 291 |
| FiniteFoldCore | New | 0 | New Init-only root |
| Public aggregate | 2,245 | 2,245 | 0 |
| LocalImportsCheck | 2,336 | 2,336 | 0 |

The isolated Picard closure no longer contains either SpecificLimits.Basic
or Algebra.Field.GeomSum in the recorded source graph. The public aggregate
still reaches them. The immediate incoming edges in that aggregate are:

| Module | Remaining immediate parents |
| --- | --- |
| Analysis.SpecificLimits.Basic | Analysis.SpecificLimits.Normed; MeasureTheory.OuterMeasure.OfFunction; Topology.MetricSpace.HausdorffDistance |
| Algebra.Field.GeomSum | Algebra.Order.CauSeq.BigOperators; Analysis.SpecificLimits.Basic |
| Algebra.Ring.GeomSum | Algebra.Field.GeomSum; Algebra.Order.Ring.GeomSum; RingTheory.IntegralDomain; RingTheory.Polynomial.Basic; Topology.Algebra.InfiniteSum.Ring |

These are canonical library dependency edges, not yet proved removable.
In particular, measure construction cannot be treated as a proved native
replacement simply because an auxiliary local proof is available.

N04 has one additional retired direct site and one lower-level site added.
All 17 cumulative removals remain REMOVED_SOURCE_UNVERIFIED.
The refreshed static manifest has 2,644 module entries, including the
new native fold root. The first source commit fe1f692 was followed by
cd6bc345 to correct the zero-fold bridge's term syntax before this
inventory refresh. There has been no compiler execution or evidence
promotion.

## N05 countable-cover and outer-measure construction (source only)

The new `Nativizer02.CoverLogicCore` uses only IndexedSetCore and Init.
It proves weakening and flattening of covers, existence of a first Nat
witness by finite-bound induction, and equality of the first-occurrence
union with the original union. CountableCore uses the native first-piece
definition and union theorem. OuterConstructorCore uses the native
flattening proof, specialized to Nat.pairEquiv.symm.

The canonical numeric construction (countable-cover infimum, normalization,
monotonicity and subadditivity) now lives in OuterConstructorCore.
The historical qualified declarations stay in the ConstructorCore namespace.
ConstructorCore itself is a compatibility facade for canonical extend,
OuterMeasure.ofFunction, inducedOuterMeasure and trim equalities.
InducedCore imports the isolated actual constructor and the lower-level
OuterMeasure.Operations, while HullCore imports the compatibility facade
where the measure/trim semantics are needed.

| Caller | Retired direct import |
| --- | --- |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/CountableCore.lean` | `Mathlib.MeasureTheory.Measure.NullMeasurable` |

| Caller | Explicit direct import added |
| --- | --- |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/CountableCore.lean` | `Mathlib.MeasureTheory.OuterMeasure.Defs` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/ConstructorCore.lean` | `Mathlib.MeasureTheory.Measure.MeasureSpaceDef` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/InducedCore.lean` | `Mathlib.MeasureTheory.OuterMeasure.Operations` |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/MeasureFoundation.lean` | `Mathlib.MeasureTheory.Measure.NullMeasurable` |

NullMeasurable is relocated from CountableCore to MeasureFoundation;
it has not disappeared globally. The other three explicit imports
expose the narrower structure, order, and canonical compatibility layers.

| Isolated root | Previous Mathlib modules | N05 Mathlib modules |
| --- | ---: | ---: |
| CoverLogicCore | New | 0 |
| CountableCore | 1,416 | 1,245 |
| OuterConstructorCore (former combined constructor) | 1,416 | 1,245 |
| ConstructorCore (compatibility facade) | 1,416 | 1,413 |
| InducedCore | 1,416 | 1,249 |
| HullCore | 1,416 | 1,413 |
| MeasureFoundation | 1,416 | 1,416 |
| Public aggregate | 2,245 | 2,245 |
| LocalImportsCheck | 2,336 | 2,336 |

The static graph for CountableCore, OuterConstructorCore and InducedCore
no longer reaches OuterMeasure.OfFunction, SpecificLimits.Basic or
NullMeasurable. The full public aggregate still needs these modules
through the canonical MeasureSpaceDef and other paths. Canonical
OuterMeasure, ENNReal, finite sums and infinite sums remain shared;
this is not full mathematical independence from Mathlib.

All 18 cumulative removed caller/import sites remain
REMOVED_SOURCE_UNVERIFIED, including the N05 relocation. No native
verification, kernel audit, evidence promotion or global closure decrease
is claimed. The refreshed static closure has 2,646 entries and all
tracked B-Tier Lean source identities reconcile with this source revision
except the standalone ATierableGlobalAudit, deliberately outside the
LocalImportsCheck closure.

## N06 sigma-algebra and measure mass isolation (source only)

SigmaPredicateCore is an Init-only predicate sigma-algebra receiver,
depending on IndexedSetCore. Its structure has the ordinary empty-set,
complement, and Nat-indexed union laws as fields. Six derived closure
theorems establish complement reversal, full-set measurability,
surjective enumeration union, countable intersection, binary union,
binary intersection and set difference (seven declarations total;
six additional laws besides the full-set result). MeasurableSetCore
supplies those fields from the actual canonical MeasurableSpace and
uses the native proofs. The live MMSM.Window and ordinary countable
additivity now call this receiver. This is not a new project axiom.

MassExtensionCore extracts generic mass extension and countable union
logic, using the existing local outer constructor. MeasureMassCore
contains ordinary measure mass bounds and countable additivity, using
the sigma-algebra receiver and the canonical MeasureSpaceDef.
MeasureFoundation retains almost-everywhere and null-measurable hull
logic and imports the extracted roots. All 30 pre-existing declaration
names are present exactly once in the split, in their original namespace.
No theorem type equivalence or compiler acceptance has been established
by the source-name comparison alone.

| Isolated root | Mathlib modules in former combined layer | N06 Mathlib modules |
| --- | ---: | ---: |
| SigmaPredicateCore | 419 (canonical adapter) | 0 |
| MeasurableSetCore | 419 | 419 |
| MassExtensionCore | 1,416 | 1,245 |
| MeasureMassCore | 1,416 | 1,413 |
| MeasureFoundation | 1,416 | 1,416 |
| Public aggregate | 2,245 | 2,245 |
| LocalImportsCheck | 2,336 | 2,336 |

The new mass-extension root reaches neither MeasureSpaceDef nor
OuterMeasure.OfFunction, SpecificLimits.Basic or NullMeasurable.
MeasureMassCore retains the canonical Measure carrier but avoids
NullMeasurable. These are isolated source-graph improvements, not
net aggregate reductions.

N06 removes no additional direct Mathlib caller edge. It adds one
explicit MeasureSpaceDef site at MeasureMassCore to expose the actual
carrier requirement. There remain 18 cumulative removed sites pending
verification; all existing entries in the replacement ledger are unchanged.
The static manifest contains 2,649 entries, all reachable from
LocalImportsCheck, with no new unresolved import frontier. The standalone
ATierableGlobalAudit remains outside that closure and was not executed.

## N07 native null ideal and almost-everywhere congruence (source only)

NullPredicateCore imports IndexedSetCore only, with an Init-only
transitive source closure. Its NullIdeal interface receives the empty,
hereditary and Nat-indexed union laws, and derives twelve theorems:
binary null union, inclusion modulo nullity (reflexivity, transitivity
and ordinary inclusion), equivalence (reflexivity, symmetry and
transitivity), symmetric-difference characterization, complement
congruence, removal iff null intersection, indexed union-error containment,
and Nat-indexed union congruence.

OuterNullCore realizes the exact interface using actual OuterMeasure
normalization, monotonicity and the existing CountableCore subadditivity
proof. It also derives null-union equivalence and AE congruence for arbitrary
countable index types. It does not import the canonical Measure,
MeasurableSpace, NullMeasurableSet or AE filter layer.

MeasureAECore preserves the existing ordinary AE and mass congruence
declarations in their original MeasureFoundation namespace. The native
null-ideal receiver relates canonical AE equality to the two directed
null differences. The removal identity and complement congruence use
the native proof. MeasureFoundation retains the measurable hull choices.
ProbabilityMass.measure_iUnion₀ uses the new countable AE congruence
receiver, and MeasureWindow.measure_iUnion_null_nat uses the actual
outer-null-ideal adapter. No new project axiom was introduced.

| Isolated root | Mathlib modules in former combined layer | N07 Mathlib modules |
| --- | ---: | ---: |
| NullPredicateCore | New | 0 |
| OuterNullCore | 1,416 (former MeasureFoundation) | 1,245 |
| MeasureAECore | 1,416 | 1,413 |
| MeasureFoundation | 1,416 | 1,416 |
| ProbabilityMass | 1,431 | 1,431 |
| MeasureWindow | 1,420 | 1,420 |
| Public aggregate | 2,245 | 2,245 |
| LocalImportsCheck | 2,336 | 2,336 |

OuterNullCore reaches neither MeasureSpaceDef nor OuterMeasure.OfFunction,
SpecificLimits.Basic or NullMeasurable. MeasureAECore retains the canonical
Measure carrier but avoids NullMeasurable. No direct Mathlib caller edge
was added or removed in N07; the existing 18 pending removals are unchanged.
The aggregate and extended Mathlib closures remain unchanged. The new
static manifest has 2,652 entries, all reachable from LocalImportsCheck
with no new unresolved import frontier.

These are isolated source-graph improvements, not compiler observations.
The original source publication attempt conflicted with concurrent main
updates; the exact candidate blobs were republished on the updated main
without a force push. The standalone ATierableGlobalAudit remains outside
this target closure and was not executed.

## N08 normalized mass and live continuity (source only)

NormalizedMassCore proves seven outer-measure mass identities from the
actual outer-measure fields and a normalization equation m(univ)=1.
Complement subtraction consumes complement additivity separately; it
does not follow from normalization alone. Full mass transfers across
a null directed gap without a measurability premise. ProbabilityMass
and MMSM.Common now use these native receivers, including finite
cancellation through ENNRealCore. The original probability class
continues to supply normalization.

MMSM.Window now uses Nativizer04.WindowContinuity for the live measurable
windows. QUANTUM_EXCLUSION.Certificates adds horizon_mass_measurable and
uses it with the specialized decreasing-window identity; unrestricted
horizon_mass is preserved. MMSM.Action and QUANTUM_EXCLUSION.Measure use
OuterNullCore directly for null unions. PrefixTightness now uses a local
monotone-mass convergence proof (MeasureWindow.tendsto_measure_iUnion_nat)
without adding measurability to its original hypotheses.
WindowContinuity also receives the local finite-subset sum supremum
identity instead of the upstream ENNReal.tsum_eq_iSup_sum declaration.

| Caller | Retired direct import |
| --- | --- |
| `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/PrefixTightness.lean` | `Mathlib.MeasureTheory.Measure.MeasureSpace` |

There is one additional removed direct site and no new direct Mathlib
site. MeasureSpace remains present at MeasureWindow and is also loaded
transitively by the canonical probability/real measure library.
The new NormalizedMassCore has 1,245 Mathlib modules in its isolated
source closure (compared with 1,431 for ProbabilityMass). It reaches
neither MeasureSpaceDef nor MeasureSpace nor the probability typeclass.
The full ProbabilityMass and measurable-window closures remain 1,431;
the aggregate and extended target remain 2,245 and 2,336 respectively.
The removed import edge is not a reduction of the full loaded graph.

The original candidate had a normalization term syntax issue and a
binary-sum proof that was tightened during static review. Two atomic
publication attempts conflicted with concurrent main updates, so the
ten exact source files were published in dependency order with guarded
non-force file updates. All nineteen cumulative removed sites remain
REMOVED_SOURCE_UNVERIFIED. The revised LocalImportsCheck manifest has
2,653 entries, all reachable with the same external frontier. No
compiler acceptance, kernel audit, evidence promotion or aggregate
closure reduction is asserted.

## Remaining inventory coverage

The old direct-external.tsv and transitive tables were generated by the
CanonicalIdentities-specific list_native_imports.py. That script invokes
Lean and computes hashes, and must not be run in the assistant workspace.
Its December 4 snapshot (186 names / 409 sites) is retained for history;
no current closure or replacement count can be inferred from it.

A full tracked-source census is still required for PriorityBase, A_TIER,
B-Tier-Major-Major, MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS,
Goldbach, both Irrationality packages, Langlands, Collatz, Primes, Zeta,
Odd Zeta, Yang-Mills, Hardy-Littlewood, TPC, master-package, sieg-und-heil
and the project-source cutouts. Vendored Mathlib and third-party staging
trees must be classified separately, not counted as our own direct
caller sites. Source symlinks, gitlinks, and package reachability must be
reported separately. No global current count is asserted here.

The source-only `ci/list_mathlib_imports_static.py` prepares a full
tracked-regular-file census at an exact Git revision using the existing
static header parser. It reads existing Git objects, does not call Lean,
Lake, hash-object, or kernel checks, and makes no theorem-evidence claims.
It is prepared but not executed against the full repository in this
assistant audit. Its output is separate from the scoped register and old
compiler-generated inventories.

```sh
python3 -B ci/list_mathlib_imports_static.py
```

The generated source census is not a Lake reachability/minimal-import
analysis. Only exact caller replacements with separately scoped evidence
may be marked closed. N01 through N08 update proof-source implementations only. No project goal, provider pin,
existing cache, worker assignment, or certified evidence status has changed.
