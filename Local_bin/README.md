# Local_bin

Research sources and their original verification records, collected since 28 December 2026.
Each project has its own dependencies. Some modules share names across projects.
Keep their build directories and Lean search paths separate.

**Start with [Satake block recovery](SatakeBlocks/ProjectRecovery.lean#L141).**
The local proof establishes `SatakeBlockRecovery F` for every `RSFamily`.
The [Ramanujan package](../Ramanujans_package/RamanujansPackage/Spine/Literature/DerivedInputs.lean#L34-L37)
still declares this statement as an axiom. Publishing the proof here leaves that
package's imports and downstream assumptions unchanged.

## Research index

| Project | Main result | Evidence and scope |
|---|---|---|
| [Satake blocks](SatakeBlocks/Results.md) | Optimal block widths for power sums of finite complex tuples. The widths are n−1 under unit product, ⌊n/2⌋ under reciprocal pairing and n for recovery at every starting index in positive rank. | [Four project checks](SatakeBlocks/ProjectRecovery.log) used cached Lean 4.33.0 imports. The [fourteen Mathlib checks](SatakeBlocks/Optimal.log) used Lean 4.33.1. The global automorphic estimate remains open. |
| [Dimension and domain extensions](DimensionDomainBatch/README.md) | Rectangular spectral gap, mixed low-frequency obstruction, unforced shear solutions, high-dimensional estimates and conditional fixed-law transfer. | [32 recorded results](DimensionDomainBatch/verification.json) on Lean 4.33.0, including two separate Ising and QQRH companions. The [16 research targets](DimensionDomainBatch/batch.json) extend beyond these results. |
| [Peng autocorrelation](PengAutocorrelation/README.md) | A cubic autocorrelation bound with constant 324761/1000000, plus restricted cases of the 2.002927 bound. | [52 modules](PengAutocorrelation/checks/modules.txt) on Lean 4.33.1. The [general theorem](PengAutocorrelation/checks/audit.txt) takes `ScalarTest` as a premise. The proof uses a different argument from [Peng 2.00069](../Peng/README.md). |
| [Collatz density and prime transfer](CollatzDeltaOne/PrimeTransferNotes/README.md) | The checked lower bound for the density of starts reaching 1 has decimal exponent 103. The pair criteria quantify the effect of a possible failure. | [Lean frontier](CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean) · [Derivation and arithmetic checks](CollatzDeltaOne/PrimeTransferNotes/Prime-transfer-frontier.md). Exponent 102 is a paper refinement. Density one remains open. |
| [Collatz positive density](CollatzDeltaOne/DensityOptimization/README.md) | Explicit lower bound for the natural density of positive starts reaching 1, with $T=2^{5694}$. | [34 modules checked](CollatzDeltaOne/DensityOptimization/Lean-check-34.txt) on Leaner-02 against `2c3f98d389c2`. The [larger interval estimate](CollatzDeltaOne/DensityOptimization/RidgeRecords.lean#L179) requires an additional construction. |
| [Collatz](Collatz/README.md) | Two reductions using valuation averages, logarithmic density and adaptive endpoint limits. | [Valuation results](Collatz/Valuation/run-logs/RESULT.txt) on Lean 4.34.0 and [endpoint audit](Collatz/EndpointLimits/runtime_logs/Audit_build.log) on Lean 4.33.0. The conclusions about Collatz require additional hypotheses. |
| [ζ(5) manuscript chain](Zeta5Chain/README.md) | A rational approximation bound with exponent 25687 and a conditional irrationality theorem. | [Six explicit mathematical inputs](Zeta5Chain/verification/result.json) remain in the [theorem statements](Zeta5Chain/MAIN_CHAIN.lean#L44). The main and native replays used Lean 4.33.0. |
| [Simplified proof libraries](SimplifiedEndpoints/README.md) | Shared lemmas and shorter proofs across zeta values, Collatz, Ising and QQRH. | [Six comparisons](SimplifiedEndpoints/verify/) on Lean 4.33.0 report 884 matching declarations and 334 definition bodies against the recorded baselines. |
| [Peng external checks](PengChecks/README.md) | A 192-bit Arb replay and paper arguments for the general, critical-profile and support-103 estimates. | The [external checks](PengChecks/replay192.log) complement the [existing Lean package](../Peng/Lean/README.md). The Lean premises `CompactScalar` and `Plans103` remain open. |

## Reading the evidence

The logs describe earlier runs with the indicated dependencies. This collection
does not claim a new CI run, independent certification, or a single combined build.
An axiom list describes the proof term. Check each theorem's type for assumptions.

* **Satake blocks** retain the [upstream license](SatakeBlocks/LICENSE-OMA.txt)
  and source attributions. The cache location in the project log is abbreviated.
  [Results](SatakeBlocks/Results.md) and [Metrics](SatakeBlocks/Metrics.md)
  describe the separate builds without the original machine-specific launchers.
* **Dimension and domain extensions** preserve the modules and verification records
  of local commit `15c0d9053`. References to the historical project use the pinned
  source in the [batch register](DimensionDomainBatch/batch.json).
* **ζ(5)** concerns Prince Anand's *Spectral Theory and Diophantine Bounds for
  Hankel Determinants of Odd Zeta Values*. The [catalog](Zeta5Chain/catalog.json)
  records the original manuscript. This archive omits the PDF and extracted text.
  The optional `--check-sources` mode requires those originals. The
  [file list](Zeta5Chain/SHA256SUMS.txt) retains the original entries for all
  included package files.
* **Peng checks** share [the certificate](../Peng/Lean/certificate.json) with
  the main project. Follow the [replay instructions](PengChecks/README.md#verification)
  from a checkout containing both folders.
