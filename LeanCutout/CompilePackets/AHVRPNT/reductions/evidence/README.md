# AHVRPNT reduction measurements

The Leaner reduction project recorded these measurements at commit `2174a7c0c4ade772339295ce0b792a1139e34386`, using Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. Its combined patch matches the Stokes reduction patch byte for byte. The original source export came from Stokes `4a8238de0ea6ab5808a249b7f8286ccd906f99a9`. The timed reduction starts at reduction-project commit `f9372b80b18ab011d9980fec0a99a4682fe3a5f9`. [Source patch](../leaner.patch)

## Source footprint

| Target | Local sources at start | Local sources after reduction | Local lines at start | Local lines after reduction |
| --- | ---: | ---: | ---: | ---: |
| A01 | 924 | 59 | 140,295 | 6,360 |
| Release aggregate | 963 | 919 | 140,785 | 122,495 |

Local counts include the selector's own source, comments and blank lines. Module and artifact-byte measurements cover imported modules. Selector closures overlap. The release row measures the aggregate, and PriorityBase has its own row. The three original measurement tables cover local imports, external imports and all tracked Lean sources. [Local closures](goal-closures.tsv) | [Mathlib and external packages](goal-mathlib.tsv) | [Physical source tree](goal-source-volume.tsv)

## Proof owners

Following the constants used by each declaration and its type through the compiled project's declarations gives 3,708 selector/module pairs across all 36 release declarations and PriorityBase. A01 reaches 58 owner modules. Its selector accounts for the 59th source file in the import closure. The reduction project's committed inventory covered A01. The full inventory incorporates the companion Leaner proof-module traversal and matches a fresh native traversal. [Proof owners](proof-owners.tsv) | [Lean traversal](proof-owners.lean)

To reproduce the table, run these commands inside the materialized reduced package with its pinned external dependencies. The comparison uses the table bundled with the package.

```sh
lake build +AHVRPNTChecks +AHVRPNTChecks.PriorityBase
output=$(mktemp)
lake env lean -j1 reductions/evidence/proof-owners.lean > "$output" &&
  diff -u reductions/evidence/proof-owners.tsv "$output"
```

## Verification receipts

The reduction project's `final-replayed-endpoints.log` compares the original and reduced declaration types and their axiom lists. All 37 use `propext`, `Classical.choice` and `Quot.sound`. Its noncompact API audit checked 2,189 original public names across 173 modules. The compact audit accounted for 19,214 declaration types, including 13 compiler-generated matcher renames. Of the 19,214 axiom sets, 19,213 were identical and the factorial nonzero instance used fewer axioms. The strict comparison by original name and exact axiom set flagged two matcher names and that instance. [Endpoint axiom inventory](endpoint-axioms.tsv) | [Original and replacement matcher names](compact-matcher-renames.tsv)

The A01 source replay compiled all 59 project modules. The release-plus-PriorityBase export held 920 source files, reused 794 compact GRH modules, and compiled the remaining 126. The replay table preserves measured compile and warm-check times from the named original receipts. Its last two rows come from the temporary project's additional single-owner restore and warm receipts. [Native replay measurements](native-replays.tsv)
