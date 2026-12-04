# Nativizer 02 — MMSM probability mass

Classification: **PREPARED_UNCOMPILED**. No `!=!` verified-replacement
entry, A-tier claim, native work receipt or final certification.

Project base: `ecc2d9409efcdfa1883197f1e5c3114f87b63eb6`. Mathlib source:
[leanprover-community/mathlib4@`db584cd6d46c92f209a44c0f1c829460d327499d`](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).
Lean: `leanprover/lean4:v4.33.0`.

## Live caller changes

- MMSM Common: `full_of_null_gap` uses the project-owned `prob_le_one`;
  `frontier_null_exceptions` uses the project-owned `prob_compl_eq_zero_iff`.
- MMSM Window: `window_mass` uses the project-owned `measure_ne_top`.
- The Common import points at the new project module. The canonical
  Mathlib probability module is still a transitive import because the
  existing public `MeasureTheory.IsProbabilityMeasure` typeclass is retained.

## Source and closure

Local module: `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/ProbabilityMass.lean`.

The extracted declarations, in dependency order, are:

1. `exists_subordinate_pairwise_disjoint`
2. `measure_iUnion₀`
3. `measure_union₀_aux`
4. `measure_add_measure_compl₀`
5. `measure_compl₀`
6. `prob_le_one`
7. `one_le_prob_iff`
8. `measure_ne_top`
9. `prob_compl_eq_one_sub₀`
10. `prob_compl_eq_zero_iff₀`
11. `prob_compl_eq_zero_iff`

Pinned upstream files:
- [NullMeasurable.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/NullMeasurable.lean)
- [MeasureSpace.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/MeasureSpace.lean)
- [Probability.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean)
- [Finite.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean)

This is declaration-level transitive extraction down to a **declared
foundation**, not a complete Mathlib import closure. Remaining external
dependencies include canonical measures, measurable and null-measurable
sets, the probability normalization field, ordinary countable additivity
(`MeasureTheory.measure_iUnion`), measure monotonicity and congruence,
`exists_measurable_subset_ae_eq`, `exists_null_pairwise_disjoint_sdiff`,
null difference invariance, set and Bool-index lemmas, ENNReal arithmetic,
and their instances and elaboration support. These are future extraction
targets. No assertion that the full transitive kernel dependency set has
been enumerated by static inspection.

The specialized proofs preserve the public caller signatures. No duplicate
global MeasureTheory declarations or new axioms are introduced. Upstream
attribution and Apache 2.0 license are retained with the copied code.

## Native validation target

Package: `B-Tier-Lean-Tree-Mirror`.
Target: `BTierLeanTreeMirror` (includes both edited callers).
A worker and exact source commit must be explicitly assigned before
compilation. No CI request or local Lean/Lake/kernel audit was performed.
The inventory and verified-replacement register remain unchanged until
matching evidence is available.

## Batch N02.2 — deeper measure foundation

Base: `4cd7ae8711ded7d67da49f6c661df9ff039465bf`. Status remains **PREPARED_UNCOMPILED**.
New module: `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/MeasureFoundation.lean`.

29 lower-level proof declarations are copied/specialized, with original
upstream proof bodies where applicable. ProbabilityMass now routes through
project-owned measurable-subset selection, disjointification, null-difference
invariance, measure congruence, countable additivity, and monotonicity.
The project-owned additivity proof reproduces the upstream extension and
countable-encoding route down to the canonical measure's `m_iUnion` and
`empty` fields.

New declarations (dependency order by sections):

- `measure_empty`
- `measure_mono`
- `measure_mono_null`
- `measure_iUnion_le`
- `measure_biUnion_le`
- `measure_biUnion_finset_le`
- `measure_iUnion_fintype_le`
- `measure_union_le`
- `measure_biUnion_null_iff`
- `ae_eq_empty`
- `ae_le_set`
- `sdiff_ae_eq_self`
- `sdiff_null_ae_eq_self`
- `measure_mono_ae`
- `measure_congr`
- `subset_toMeasurable`
- `measurableSet_toMeasurable`
- `measure_toMeasurable`
- `exists_measurable_superset_ae_eq`
- `toMeasurable_ae_eq`
- `compl_toMeasurable_compl_ae_eq`
- `exists_measurable_subset_ae_eq`
- `exists_null_pairwise_disjoint_sdiff`
- `extend_eq`
- `extend_iUnion_nat`
- `extend_empty`
- `extend_iUnion`
- `measure_eq_extend`
- `measure_iUnion`

Additional upstream sources (same Mathlib pin):
- [Mathlib/MeasureTheory/OuterMeasure/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/Basic.lean)
- [Mathlib/MeasureTheory/OuterMeasure/AE.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/AE.lean)
- [Mathlib/MeasureTheory/OuterMeasure/Induced.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/Induced.lean)
- [Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean)
- [Mathlib/MeasureTheory/Measure/NullMeasurable.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/NullMeasurable.lean)
- [Mathlib/MeasureTheory/Measure/AEDisjoint.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/AEDisjoint.lean)

The initial batch's remaining-dependency list above is historical. The
current stopping boundary includes canonical Mathlib types, `toMeasurable`
choice and `exists_measurable_superset`, `OuterMeasureClass` fields,
`rel_iSup_tsum`, disjointed/encoding lemmas, ENNReal and filter/set infrastructure,
and implicit elaboration/simp dependencies. A theorem-level extraction is not
an import-closure elimination or an audited kernel dependency graph.

No existing MMSM public statement, caller source, lake manifest, toolchain or
provider pin is changed in this batch. The previously edited callers inherit
the deeper implementation through ProbabilityMass. No compiler request,
local Lean/Lake/kernel audit, evidence promotion or verified replacement entry.

## Batch N02.3 — countable encoding and measurable hulls

Base: `c90a669f2248552bf4f8aedb0c1f9dc45e1d408a`. Classification: **PREPARED_UNCOMPILED**.

New modules:
- `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/CountableCore.lean` (12 declarations)
- `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/HullCore.lean` (6 declarations)

The existing MeasureFoundation adds one project-owned `toMeasurable`
choice definition, reproducing the upstream three-case construction with a
local fallback measurable superset. Its former local proof bodies now refer
to this choice and the local countable encoding. Measure monotonicity and
empty mass use the canonical outer-measure structure fields directly,
rather than the generic OuterMeasureClass API. The countable subadditivity
proof uses a least-index disjointification and the local additive encoding
reduction. The lower-level HullCore approximation constructs a measurable
superset as a countable intersection approaching the trim infimum.

New declaration-level inventory (19 declarations):
- `iSup_decode₂`
- `iUnion_decode₂`
- `iUnion_decode₂_cases`
- `iUnion_decode₂_disjoint_on`
- `tsum_iSup_decode₂`
- `tsum_iUnion_decode₂`
- `rel_iUnion_tsum`
- `disjointedNat`
- `disjointedNat_subset`
- `disjoint_disjointedNat`
- `iUnion_disjointedNat`
- `outerMeasure_iUnion_le`
- `outerMeasure_le_trim`
- `outerMeasure_trim_eq_iInf`
- `exists_measurable_superset_eq_trim`
- `measure_trimmed`
- `measure_eq_trim`
- `exists_measurable_superset`
- `toMeasurable`

Additional pinned upstream sources:
- [NatInt.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/InfiniteSum/NatInt.lean)
- [Encodable/Lattice.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Logic/Encodable/Lattice.lean)
- [Disjointed.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Order/Disjointed.lean)
- [Induced.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/Induced.lean)
- [MeasureSpaceDef.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean)

Remaining external boundaries include `inducedOuterMeasure_eq_iInf`,
`OuterMeasure.le_trim_iff`, canonical outer measure and trim definitions and
fields, `tsum_extend_zero`, elementary encoding, ENNReal limit and lattice
facts, canonical measurable spaces/measure/probability types, and tactic and
simp dependencies. Local source references do not establish a kernel-level
transitive dependency audit or eliminate the Mathlib imports. The old
MeasureFoundation hull lemmas are internal candidates; their statements now
refer to the project-owned hull function. MMSM public statements and callers
remain unchanged. No compiler request, local Lean/Lake/kernel audit, verified
replacement entry or evidence promotion.

## Batch N02.4 — induced outer measure and infinite-sum reindexing

Base: `0595385365edde349710a67877ba009ad03adcc4`. Classification: **PREPARED_UNCOMPILED**.
New module: `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/InducedCore.lean` (10 declarations). Two additional declarations
in CountableCore bring this batch to 12 new declarations and N02 to 71.

The local induced-measure proof chain now reproduces the pinned upper-bound,
maximality, extension subadditivity/monotonicity, equality on the defining
class, and infimum formulas. HullCore refers explicitly to the local
`le_inducedOuterMeasure` and `inducedOuterMeasure_eq_iInf` proofs.
CountableCore replaces its call to upstream `tsum_extend_zero` with an
ENNReal-specialized local proof through the canonical HasSum reindexing
interface. MeasureFoundation reuses the local extension equality and now
explicitly enables the noncomputable section for its classical hull choice.

New declaration-level inventory:
- `ofFunction_le`
- `ofFunction_eq`
- `le_ofFunction`
- `extend_eq`
- `extend_iUnion_le_tsum_nat'`
- `extend_mono'`
- `le_inducedOuterMeasure`
- `inducedOuterMeasure_eq_extend'`
- `inducedOuterMeasure_eq'`
- `inducedOuterMeasure_eq_iInf`
- `tsum_eq_of_injective`
- `tsum_extend_zero`

Pinned upstream source:
- [OfFunction.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/OfFunction.lean)
- [Induced.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/Induced.lean)
- [InfiniteSum/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean)
- [InfiniteSum/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean)

The canonical `OuterMeasure.ofFunction`, `inducedOuterMeasure`,
`OuterMeasure.trim`, `MeasureTheory.extend`, `Injective.hasSum_iff`,
`ENNReal.summable`, finite-sum and lattice lemmas, foundational measure types
and typeclass instances, and elaboration dependencies remain external.
This is a deeper source extraction, not a fully enumerated kernel dependency
closure. The local proof bodies do not themselves establish compile success.
No MMSM public statement, caller source, lake manifest, toolchain or provider
pin is changed. No compiler request, local Lean/Lake/kernel audit, verified
replacement entry or evidence promotion.

## Batch N02.5 — outer-measure constructors and summation-filter reindexing

Base: `22fee2ae2ccac5feb0413cc3b0d825c699322963`. Classification: **PREPARED_UNCOMPILED**.
New module: `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/ConstructorCore.lean` (10 declarations). Two new CountableCore proof
declarations make 12 additional declarations, 83 cumulative N02 declarations.

The full pinned `OuterMeasure.ofFunction` body, including empty mass,
monotonicity and countable-subadditivity fields, is copied into the project
rather than merely wrapped. The extension, induced outer measure and trim
value functions now use local definitions. The local copies retain the
canonical Mathlib outer-measure carrier. Four definitional equality bridges
express compatibility with the canonical constructors. InducedCore uses the
local constructors, and HullCore uses the explicit trim compatibility bridge
at its existing canonical interface. MeasureFoundation uses the local mass
extension in its internal lemmas; MMSM's public caller types remain unchanged.
CountableCore also uses the local additive versions of the pinned summation
filter comap and unconditional reindexing proofs, replacing its explicit
call to upstream `Injective.hasSum_iff`.

New declaration-level inventory:
- `massExtend`
- `massExtend_eq`
- `massExtend_eq_mathlib`
- `ofFunctionNative`
- `ofFunctionNative_eq_mathlib`
- `ofFunctionNative_apply`
- `inducedNative`
- `inducedNative_eq_mathlib`
- `trimNative`
- `trimNative_eq_mathlib`
- `hasSum_comap_iff`
- `hasSum_iff`

Pinned upstream sources:
- [OfFunction.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/OfFunction.lean)
- [Induced.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/OuterMeasure/Induced.lean)
- [InfiniteSum/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean)

Remaining external boundaries include canonical Measure, OuterMeasure and
MeasurableSpace types, canonical probability instances and ENNReal; the
canonical definitions referenced by the four compatibility lemmas; the
positive error-budget family `ENNReal.exists_pos_sum_of_countable`,
`ENNReal.tsum_prod`, `ENNReal.tsum_add`, pair-equivalence reindexing,
`SummationFilter.comap_filter`, `SummationFilter.comap_unconditional`,
`Finset.sum_preimage`, ENNReal summability, limit/lattice facts and
elaboration dependencies. The source remains a partial declaration-level
extraction, not a fully enumerated or Mathlib-free import closure. The rfl
compatibility proofs and adapted call sites require native elaboration;
no compile or kernel audit was performed. No public MMSM statement,
caller source, manifest, provider pin, toolchain or evidence state changes.

## Batch N02.6 — ENNReal series and positive error budgets

Base: `6488766b81028a562dbf2dc070ac3c1fd92ea1dc`. Classification: **PREPARED_UNCOMPILED**.
New module: `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/SeriesCore.lean` (15 declarations, 98 cumulative N02 declarations).

The local ENNReal series layer reproduces the pinned finite-supremum
summability construction, NNReal coercion, product and additive sums.
The comparison lemmas use the local finite-subset supremum formula. The
real geometric-series proof, positive encoded sequence, NNReal budget and
ENNReal budget are copied with project-owned dependency links. In particular,
the countable-cover outer-measure constructor now explicitly uses the local
positive budget and series identities; CountableCore and InducedCore also
use the local sum comparison/summability results.

New declaration-level inventory:
- `hasSum_coe`
- `tsum_coe_eq`
- `hasSum`
- `summable`
- `tsum_eq_iSup_sum`
- `tsum_prod`
- `tsum_add`
- `tsum_le_tsum`
- `sum_le_tsum`
- `le_tsum`
- `hasSum_geometric_of_lt_one`
- `hasSum_geometric_two'`
- `posSumOfEncodable`
- `exists_pos_sum_nnreal`
- `exists_pos_sum_of_countable`

Pinned upstream source:
- [InfiniteSum/ENNReal.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean)
- [SpecificLimits/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecificLimits/Basic.lean)

Remaining boundaries include canonical ENNReal/NNReal/Real, HasSum,
Summable, finite sums and topology, `tendsto_atTop_iSup`, the generic
summable product/addition proofs, `tendsto_pow_atTop_nhds_zero_of_lt_one`,
`hasSum_iff_tendsto_nat_of_nonneg`, `geom_sum_eq`, geometric-series scalar
multiplication, `Summable.comp_injective`, `hasSum_le_inj`, summation-filter
and encoding infrastructure, and the previous canonical carrier and
compatibility dependencies. The additional explicit imports are existing
foundation modules, not evidence of reduced transitive Mathlib imports.
No native compilation, kernel audit, proof certification or evidence promotion.
No public MMSM statement, caller source, manifest, provider pin or toolchain
is changed.

## Batch N02.7 — limits and finite geometric sums

Base: `da0f0b5c7b80df34c25d15ff1645e192da593285`. Classification: **PREPARED_UNCOMPILED**.
New module: `B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/NativeImports/Nativizer02/LimitCore.lean` (11 declarations). Five additional declarations
in SeriesCore bring this batch to 16 new declarations and N02 to 114.

The local limit module copies the monotone LUB, conditional supremum and
complete-supremum convergence proofs, the positive-power growth and
reciprocal-power decay proofs, and the finite geometric sum chain down to
the commuting semiring identity. SeriesCore now uses the local complete
supremum convergence proof, and its geometric series uses the project-owned
power decay and finite geometric formula. Its new partial-sum equivalences
connect arbitrary finite subsets, natural initial segments, ENNReal,
NNReal and nonnegative real HasSum statements.

New declaration-level inventory:
- `tendsto_atTop_isLUB`
- `tendsto_atTop_ciSup`
- `tendsto_atTop_iSup`
- `tendsto_add_one_pow_atTop_atTop_of_pos`
- `tendsto_pow_atTop_atTop_of_one_lt`
- `tendsto_pow_atTop_nhds_zero_of_lt_one`
- `geom_sum₂_with_one`
- `geom_sum₂_mul_add`
- `geom_sum₂_mul`
- `geom_sum_mul`
- `geom_sum_eq`
- `tsum_eq_iSup_sum'`
- `tsum_eq_iSup_nat`
- `hasSum_iff_tendsto_nat_ennreal`
- `hasSum_iff_tendsto_nat_nnreal`
- `hasSum_iff_tendsto_nat_of_nonneg`

Pinned upstream source:
- [Mathlib/Analysis/SpecificLimits/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecificLimits/Basic.lean)
- [Mathlib/Topology/Order/MonotoneConvergence.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/MonotoneConvergence.lean)
- [Mathlib/Algebra/Ring/GeomSum.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Ring/GeomSum.lean)
- [Mathlib/Algebra/Field/GeomSum.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Field/GeomSum.lean)
- [Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean)

Remaining external boundaries include canonical topology and convergence
classes, the convergence-class field, order/Archimedean lemmas, reciprocal
limit and finite-sum arithmetic, commuting algebra infrastructure,
`Summable.comp_injective`, `hasSum_le_inj`, generic summation-filter and
product/addition proofs, the canonical measure and real-number structures,
and implicit elaboration/simp dependencies. The copied source is not an
exhaustive kernel dependency graph or a verified import reduction.
No native compilation, kernel audit, evidence promotion or verified
replacement entry. No public MMSM statement, caller source, manifest,
provider pin or toolchain change.
