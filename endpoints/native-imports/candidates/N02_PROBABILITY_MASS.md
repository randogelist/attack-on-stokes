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
