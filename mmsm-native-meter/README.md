# MMSM native measurement on Leaner 2

`mmsmNativeDagERC` selects `MMSMPhysical.LocalNative.Deterministic.PW.equivalence` from the r15 `PW.main` module. This is the equivalence for a fixed family of laws and the constructed native flow. The shorter theorem named `PW.main` only pairs the two deterministic providers.

The private request name is `mmsm-native-dag-erc-<first 10 characters of the measurement commit>-e02-r1`. The action checks the native lease and compares the existing input tree IDs with those in `fcc25b5581d67ffa21e187b0103b43eeddce72a0`. Only a matching offline, no-build restoration of the proof can proceed. The standalone exporter may build offline with Lean 4.33.0.

## Results

- `MMSM_DAG_RESULT` reports declarations, distinct outgoing dependency edges, modules, external names and depth in edges. The shared `qqrh-erc/dag/ExportDag.lean` follows constants in types and available values, excluding self edges. The project graph ends at `Init`, `Std`, `Lean` and `Mathlib` prefixes. `MMSM_DAG_MODULE` rows give the corresponding module, declaration count and module dependencies. `MMSM_FULL_GRAPH_RESULT` gives the uncut graph totals after checking the root and footer against the bounded traversal.
- `MMSM_ERC_RESULT` counts every uncompressed default LeanExport 3.1.0 record, including one metadata header. A grouped inductive record can introduce several declarations. The reader checks independent byte and line totals, the final theorem and its type and value references, and agreement with `#print axioms`. The size of the export and the count of graph nodes measure different things.
- `MMSM_METER_COMPLETE` identifies the private E-backed directory with `project.json`, `full.json`, `theorem.jsonl.gz`, the summaries and the input receipt. Require a matching successful terminal worker result. This is a measurement of one proof, without a new proof of quantum exclusion or independent kernel certification.
