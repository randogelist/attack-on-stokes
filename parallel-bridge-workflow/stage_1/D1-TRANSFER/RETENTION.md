# D1-TRANSFER retention and truncation map

**Lifecycle:** retained B-Tier research source.  
**Audit type:** static source read only.  
**Verification:** no current Lean, Lake, kernel, CI, or native-worker execution was performed.

The enclosing stage assignment has been worked through, but this directory is not disposable packet output. It contains unique Lean source, mathematical research notes, and historical receipts. Every file in the directory has been read or tail-checked for this retention pass.

## Truncation result

No literal source truncation was found.

- All 24 Lean files end with complete declarations. Files using explicit namespaces have matching final `end` commands.
- No Lean file ends inside a tactic block, term, comment, or declaration.
- `H0108Audit.lean` is intentionally a three-line declaration probe.
- The Python compiler script and JSON records have complete textual endings.
- The historical compiler receipts end with explicit completion or exit-status lines.

Several modules are **semantically incomplete at the project endpoint**. Those cutoffs are open mathematical obligations, not damaged files.

## Retained Lean source

### Three-dimensional contracts and comparison obstructions

Retain:

- `EuclideanContract3D.lean`
- `PeriodicContract3D.lean`
- `H0108DimensionalBridge.lean`
- `FiniteFrontTransfer.lean`
- `FourierMomentBounds.lean`
- `LocalizedDatum.lean`
- `NonlinearComparison.lean`
- `VorticityComparison.lean`
- `WeakMomentum.lean`
- `TimeTrace.lean`

These files contain unique adapters, finite-front reductions, localized comparison identities, Fourier-moment lemmas, weak-momentum calculations, and time-trace machinery. Their strongest current cutoffs are:

1. `EuclideanContract3D.lean` reconstructs the dimensional contract from a literal witness only after supplying compact-window moment or Bessel-weighted Fourier hypotheses. The analytic moment upgrade remains unformalized.
2. `H0108DimensionalBridge.lean` proves that a finite periodic endpoint forces divergence of a fixed localized vorticity-test deficit. It does not bound that deficit and therefore does not exclude the endpoint.
3. `TimeTrace.lean` proves a scalar continuous-trace lemma. The passage from all scalar probes to equality of the selected velocity representatives and the full native contract is not assembled.
4. Neither physical domain-transfer implication is proved.

`H0108Audit.lean` is a historical declaration probe. Retain it only while its separate audit receipt is useful; it may later be archived with that receipt rather than migrated into the live source tree.

### Low-dimensional and planar route

Retain:

- `LowDimTransfer.lean`
- `PlanarEnstrophy.lean`
- `PlanarExpandingSquares.lean`
- `PlanarFourierControl.lean`
- `PlanarFourierSums.lean`
- `PlanarInitialDerivatives.lean`
- `PlanarLaplacianLimit.lean`
- `PlanarLocalCompactness.lean`
- `PlanarPalinstrophy.lean`
- `PlanarPeriodicRestart.lean`
- `PlanarTestSeparation.lean`
- `PlanarTimeIntegration.lean`
- `PlanarWeakLimit.lean`

`PlanarPeriodicRestart.lean` reaches the native periodic theorem `planar_NSE_B`; that branch is not semantically truncated at the periodic endpoint.

The whole-plane branch ends at a weak velocity/stress and distributional-Laplacian package. It does not construct the native global classical velocity-pressure pair, pressure regularity, smoothness, or every compact-window Fourier moment required for `AllDimensions.NSE_A 2 ν`. Thus no whole-plane `planar_NSE_A` endpoint is present.

## Retained research notes

Retain as human-authored mathematical records:

- `dimension-two.md`
- `dimension-three-contracts.md`
- `energy-scaling.md`
- `expanding-periodic-boxes.md`
- `local-pressure.md`
- `localized-initial-window.md`
- `notes.md`
- `per-cube-uniqueness.md`
- `periodic-limit.md`
- `serrin-continuation.md`
- `smooth-prefix.md`
- `time-trace.md`
- `unit-torus-scaling.md`

These notes consistently identify the missing comparison estimates, pressure/uniqueness steps, moment upgrade, and continuation assembly. They are proof outlines and obstruction analyses, not current Lean receipts.

## Historical evidence records

Retain without evidence promotion:

- `combined-lean-receipt.txt`
- `finite-front-lean-receipt.txt`
- `h0108-local-audit.txt`
- `h0108-revision-comparison.txt`

The combined historical script names 21 modules. `FiniteFrontTransfer.lean` has its separate historical receipt, `H0108Audit.lean` has its separate declaration audit, and `TimeTrace.lean` has no compiler receipt in this directory. This split must not be rewritten as one current verification claim.

## Retired workflow outputs and local execution script

Generated workflow records:

- `packet.json`
- `packet.md`
- `status.json`

These may be archived or removed after the source and human notes have a stable destination. `status.json` correctly records that the packet worker verification was not run; historical compiler receipts do not change that status.

`check-contract-bridges.py` is a historical local compiler script. It invokes Lean and computes file hashes. It must not be run under the current workflow contract. Preserve it only as historical reproduction metadata until the receipts and source set are archived together.

## Migration rule

Do not delete or rename this directory merely because `D1-TRANSFER_done.txt` exists. A later migration must:

1. choose a stable destination for every retained Lean module and human-authored note;
2. preserve local import relationships or update every consumer;
3. preserve historical receipts as historical evidence only;
4. keep each semantic cutoff explicit rather than presenting it as a proved transfer theorem;
5. use an explicitly assigned native E-worker if compilation is requested;
6. remove generated packet records and the historical local compiler script only after the retained material has an approved home.

No work-pass, final certification, database admission, or published binary is asserted by this file.
