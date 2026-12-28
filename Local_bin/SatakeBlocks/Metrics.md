# Comparing the Satake proofs in Lean

Replacing one helper in the [submitted proof](https://github.com/lefttosolve2/open-math-agents/blob/ef6d8029acdce3fa34a364f9a40982e6d941cd5c/proofs/arxiv-1812.05203.lean) reduced the number of distinct expression nodes in its four local theorem bodies by **8.7%**. The replacement uses the [project’s direct product inequalities](https://github.com/randogelist/attack-on-stokes/blob/04e1c12fb487a74702da34c9b40a2cc33bc39020/langlands-assembly/LanglandsAssembly/PLSIHVRSatakeTransport.lean#L126-L144) in place of the helper’s final `nlinarith` step. Lean checked structural equality of the two helper types and of the two main theorem types with `Expr.equal`. Both versions depend only on `propext`, `Classical.choice` and `Quot.sound`.

| Scope | Submitted | Direct argument | Reduction |
|---|---:|---:|---:|
| Unit-product helper, distinct nodes | 1,562 | 324 | 79.3% |
| Unit-product helper, distinct constants | 187 | 57 | 69.5% |
| Four local proofs, distinct nodes | 6,745 | 6,161 | 8.7% |
| Four local proofs, distinct constants | 455 | 447 | 1.8% |

Both main theorem bodies have the same direct counts of 1,937 nodes and 233 constants. The change occurs in the helper. The local totals include the main proof, the unit-product argument, the bound on each radius, and phase recurrence. Common subexpressions across them are counted once. Adding individual helper sizes would overcount shared work.

The original project lemma uses a `SatakeDatum` record. Its direct counts are 322 nodes and 60 constants. The controlled comparison above uses [the same finite tuple inputs as the submission](MetricsMatched.lean), so it also covers rank zero. With unit product, the product of the other radii is at most one. Multiplying that inequality by the chosen radius gives the required lower bound of one.

## Other declarations in the same file

| Root | Direct constants | Direct nodes | Nodes across local proofs |
|---|---:|---:|---:|
| `globalDisproof` | 20 | 119 | 119 |
| `localDisproof` | 29 | 157 | 157 |
| `Comparison.inhabitedFailure` | 43 | 245 | 245 |
| `Comparison.sharpPrefactor` | 112 | 759 | 759 |
| `Comparison.radial_iff_powerSums` | 149 | 797 | 8,048 |
| `Comparison.oddCancellation` | 226 | 2,553 | 8,840 |

Those rows concern different claims. The counts measure elaborated expression structure. They do not measure LeanExport records, build time, kernel cost or mathematical strength.

## What was measured

[Metrics.lean](Metrics.lean) runs after elaboration of [Compare.lean](Compare.lean) and, for the matched check, [MetricsMatched.lean](MetricsMatched.lean). It reads terms directly from Lean’s environment. [All counts and local theorem names](Compare-matched-metrics.tsv) include generated declarations, and [the baseline table](Compare-metrics.tsv) covers the original file alone. The 26 baseline rows were unchanged after adding the two matched declarations. Repeating the matched run gave a byte-identical table. The [check log](Metrics-check.log) includes the version, source hashes and both equality checks.

* `direct_constants` counts distinct names of `Expr.const` occurrences in the root proof body using Lean’s `getUsedConstantsAsSet`. A name counts once regardless of universe instantiations.
* `root_dag` counts distinct expression nodes by structural equality using `ExprStructMap`. `root_tree` counts expression occurrences along every path. Both include binder annotations expressed as terms, and neither traverses the body of a referenced constant.
* `local_decls` follows references recursively from the root’s type and value through declarations in the same file, including the root. The traversal stops at imports. `local_theorems` and `proof_names` identify the theorem bodies in that set, including generated helpers.
* `proof_constants` and `proof_dag` count distinct constant names and distinct expression nodes across those local theorem bodies. Imported names can be referenced, but imported proofs are never expanded. `proof_tree` sums unshared sizes, using each reachable local proof once. The declaration types and bodies of definitions guide dependency traversal but contribute no separate nodes to these proof-body totals.

## Reproduce

To reproduce the original counts, concatenate [Compare.lean](Compare.lean) and [Metrics.lean](Metrics.lean). For the matched comparison, insert [MetricsMatched.lean](MetricsMatched.lean) between them. Check each combined source with Lean 4.33.1 against Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The lines beginning with `PROOF_METRIC` contain the tab-separated fields.
