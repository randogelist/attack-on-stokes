# D1-TRANSFER retention and truncation map

**Lifecycle:** retained B-Tier research source.  
**Audit type:** static source read only.  
**Verification:** no current Lean, Lake, kernel, CI, or native-worker execution was performed.

The enclosing stage assignment has been worked through, but this directory is not disposable packet output. It contains unique Lean source, mathematical research notes, and historical receipts.

## Truncation result

No literal source truncation was found. The original 24 Lean files all ended with complete declarations; files using explicit namespaces had matching final `end` commands. Several modules remain semantically incomplete at the project endpoint. Those cutoffs are open mathematical obligations, not damaged files.

## Completed historical batch

The following files were fully reread, marked at both boundaries, renamed `_done`, and made inert or retained as historical exact-scope records:

- `status_done.json` — generated scheduler status; verification remained `NOT_RUN`;
- `H0108Audit_done.lean` — three-line declaration probe, now an inert archival comment;
- `check-contract-bridges_done.py` — former local Lean/hash script, now inert and forbidden as an execution route;
- `h0108-local-audit_done.txt` — historical declaration audit;
- `h0108-revision-comparison_done.txt` — historical source-revision comparison;
- `finite-front-lean-receipt_done.txt` — historical exact-target Lean receipt; its existing hashes were preserved and not recomputed.

The former unmarked paths were removed only after the `_done` records were created. None of these records establishes current-branch verification.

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

Their strongest current cutoffs are:

1. `EuclideanContract3D.lean` reconstructs the dimensional contract from a literal witness only after supplying compact-window moment or Bessel-weighted Fourier hypotheses. The analytic moment upgrade remains unformalized.
2. `H0108DimensionalBridge.lean` proves that a finite periodic endpoint forces divergence of a fixed localized vorticity-test deficit. It does not bound that deficit and therefore does not exclude the endpoint.
3. `TimeTrace.lean` proves a scalar continuous-trace lemma. The passage from all scalar probes to equality of selected velocity representatives and the full native contract is not assembled.
4. Neither physical domain-transfer implication is proved.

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

`PlanarPeriodicRestart.lean` reaches the native periodic theorem `planar_NSE_B`. The whole-plane branch ends at a weak velocity/stress and distributional-Laplacian package; it does not yet construct the native classical pair or all compact-window Fourier moments required for `AllDimensions.NSE_A 2 ν`.

## Retained research notes

Retain the human-authored Markdown records, including `notes.md`, `dimension-two.md`, `dimension-three-contracts.md`, the comparison/pressure/uniqueness notes, the continuation notes, and the time-trace note. They are mathematical arguments and obstruction analyses, not current Lean receipts.

## Historical evidence records

Retain without evidence promotion:

- `combined-lean-receipt.txt` — not yet worked through file-by-file in this retirement phase;
- `finite-front-lean-receipt_done.txt`;
- `h0108-local-audit_done.txt`;
- `h0108-revision-comparison_done.txt`.

`TimeTrace.lean` has no compiler receipt in this directory. The receipt split must not be rewritten as a single current verification claim.

## Remaining generated records

The generated `packet.json` and `packet.md` remain pending their own complete reread, boundary markers, and `_done` renames. The completed `status_done.json` records that no packet worker ran.

## Migration rule

Do not delete this directory merely because `D1-TRANSFER_done.txt` exists. A later migration must:

1. choose a stable destination for every retained Lean module and human-authored note;
2. preserve local import relationships or update every consumer;
3. preserve historical receipts as historical evidence only;
4. keep each semantic cutoff explicit rather than presenting it as a proved transfer theorem;
5. use an explicitly assigned native E-worker if compilation is requested;
6. finish the file-by-file `_done` protocol before deleting the directory.

No work-pass, final certification, database admission, or published binary is asserted by this file.
