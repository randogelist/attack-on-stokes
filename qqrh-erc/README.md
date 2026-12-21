# QQRH export record counts

The named Lake target `qqrhERC` measures two declarations from
`QQRH_PartA.Combined` on Leaner 2. It invokes LeanExport separately for
each root with the default format 3.1.0 options.

* `QQRHPrimeRootArithmetic.PartA.partAB` concludes Mathlib's Riemann hypothesis.
* `QQRHPrimeRootArithmetic.PartA.unified` also records the generic implication,
  the Part B witness and cofinal slopes.

The proof source is [the unified build](https://github.com/randogelist/attack-on-stokes/commit/7d316c4857b7c5a8a52de1b62e7850e55833166c).
Use only with its unchanged proof and dependency trees. The controller checks
the request, checkout and native slot. The action runs freshly after cache
probes. It requires a cache-only restore of the sibling proof package.
A missing proof import stops the action. If the worker has no installed
launcher, the meter builds the pinned exporter offline in its own package.
The six files under `lean4export/` come unmodified from
[leanprover/lean4export v4.33.0](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659)
under the [Apache 2.0 license](lean4export/LICENSE).

The standalone resolver selects the first directory for each top-level
namespace. Part A and Part B both supply AngularMaster modules. The meter
merges split directories through symlinks in its private checkout, rejects
conflicting module files and leaves every original library unchanged.

Each ERC includes one metadata line and every subsequent NDJSON record.
The reader compares line and byte totals to a separate decompression,
resolves names, counts grouped inductive declarations individually and
checks the final theorem's type and proof references. It reports axiom names.
The two streams share dependencies, so adding their counts would double-count
shared records. The figures measure serialized output. They do not certify
a theorem or replay it in another kernel.

Each export is split into contiguous gzip parts of up to one million
lines. Four GNU wc workers count disjoint sets of parts in parallel.
The reader checks the decompressed records in their original order.
The prepared parts and count-four.sh remain together for future recounts.
Only counts, identities and diagnostics enter the job log.
