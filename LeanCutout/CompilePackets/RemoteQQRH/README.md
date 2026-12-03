# QQRH wedge exclusion and the residual Riemann hypothesis criterion

This packet checks that Mathlib’s Riemann zeta function has no zero in the wedge `0 < Re(s) < 1`, `|Im(s)| < 13 |Re(s) − 1/2|`. The slope-13 result has no research premise. The same sources identify the remaining angular derivative sign condition equivalent to Mathlib’s `RiemannHypothesis`.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Zero-free wedges | `QQRH.two`, `QQRH.ten`, `QQRH.eleven`, `QQRH.of_sq_lt_122`, `RHMaster.QQRH_thirteen` | Fixed slopes 2, 10, 11 and 13, and every real slope with 1 ≤ m and m² < 122. |
| Finite-radius anchor | `QQRH.second_full_x_monotone`, `QQRH.second_full_x_range_anchor`, `QQRH.second_full_x_positive` | For 0 < r ≤ 255/7 the angular profile is monotone on [−1, 1] and has nonnegative derivative on (−1, 1). Strict positivity includes r = 0 and both angular endpoints. |
| Known angular region | `RHMaster.actualAngularSlope_nonnegative_on_known_region` | For positive r and −1 < x < 1, nonnegativity holds if r ≤ 255/7 or −84/85 < x. |
| Remaining sign condition | `RHMaster.native_RH_of_angularResidualNonnegative`, `RHMaster.native_RH_iff_angularResidualNonnegative` | RH follows assuming the angular slope is nonnegative for every r > 255/7 and −1 < x ≤ −84/85. The converse also holds. This premise remains open. |
| All and cofinal slopes | `RHMaster.rh_iff_allSlopeQQRH`, `RHMaster.rh_iff_cofinalSlopeQQRH` | RH is equivalent both to wedge exclusion at every positive slope and to wedge exclusion at arbitrarily large slopes. |

## Build and audit

From the repository root, choose a fresh destination and run the packet’s default Lake target.

```sh
python3 LeanCutout/CompilePackets/RemoteQQRH/packet.py stage /tmp/remote-qqrh
cd /tmp/remote-qqrh
lake build
```

[RemoteQQRHChecks.lean](RemoteQQRHChecks.lean) checks expanded types for the slope-13 wedge, finite-radius positivity, residual sign criterion and all-slope equivalence. For every named result in the table, it collects transitive axiom dependencies and fails the build if it finds an axiom outside `propext`, `Classical.choice` and `Quot.sound`. A dependency on `sorryAx` also fails the audit.

[The Leaner build receipt](verification.json) records the source and checker hashes, the four root cache entries and the observed axioms. The native producer compiled 111 modules. A clean consumer restored all 111 with `lake --no-build build`, then reran the checker against the restored modules. Each restored `.olean` matched both the producer file and its shared cache artifact by SHA-256.

## Source and foundation

The private upstream is `randogelist/QUASIQUASI-RIEMANN-HYPOTHESIS` at `ae2d1401c94fa8d4c3c2d178d8a2965df0010718`. All 110 project modules belong to the two nested `RH_MASTER_CLOSURE_ANGULAR_LEAN_v0_1_1_FIX1` directories. [The source register](sources.json) records the package directory, each module’s repository provider and the SHA-256 of its pinned Git blob. Append the module name with dots replaced by slashes and `.lean` to the upstream directory to locate each original.

The packet reuses 65 files already in LeanCutout and supplies 45 additional files. Staging verifies the content hashes before writing the Lake workspace. The shared QQRH dependency lock pins Lean 4.33.0’s Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d` and its transitive packages. Upstream attributes the third-party `RiemannHypothesis` sources to `alejandrozu/RiemannHypothesis-Formalization` at `753938937e624d1c8bbe4c208517660a672d1b8e`, derived from `TristenHarr/RiemannHypothesis`. Its [Apache license](RiemannHypothesis-Apache-2.0.txt) is included.
