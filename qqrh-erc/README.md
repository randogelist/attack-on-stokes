# QQRH export record counts

The named Lake target `qqrhERC` measures two declarations from
`QQRH_PartA.Combined` on Leaner 2. It invokes the installed LeanExport
launcher separately for each root, with the default format 3.1.0 options.

* `QQRHPrimeRootArithmetic.PartA.partAB` concludes Mathlib's Riemann hypothesis.
* `QQRHPrimeRootArithmetic.PartA.unified` also records the generic implication,
  the Part B witness and cofinal slopes.

The proof source is [the unified build](https://github.com/randogelist/attack-on-stokes/commit/7d316c4857b7c5a8a52de1b62e7850e55833166c).
Use only with its unchanged proof and dependency trees. The controller checks
the request, checkout and native slot. The action runs freshly after cache
probes. It requires a cache-only restore of the sibling proof package.
A missing exporter or import stops the action.

Each ERC includes one metadata line and every subsequent NDJSON record.
The reader compares line and byte totals to a separate decompression,
resolves names, counts grouped inductive declarations individually and
checks the final theorem's type and proof references. It reports axiom names.
The two streams share dependencies, so adding their counts would double-count
shared records. The figures measure serialized output. They do not certify
a theorem or replay it in another kernel.

Only counts, identities and diagnostic messages enter the job log.
The private gzip streams and full logs remain in the worker's home directory.
