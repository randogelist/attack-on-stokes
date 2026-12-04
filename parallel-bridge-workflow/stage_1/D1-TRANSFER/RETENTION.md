# D1-TRANSFER retention and truncation map

**Lifecycle:** retained B-Tier research source.  
**Audit type:** static source read only.  
**Verification:** no current Lean, Lake, kernel, CI, or native-worker execution was performed.

The enclosing stage assignment has been worked through, but this directory is not disposable packet output. It contains unique Lean source, mathematical research notes, and historical receipts.

## Truncation result

No literal source truncation was found. The original 24 Lean files all ended with complete declarations; files using explicit namespaces had matching final `end` commands. Several modules remain semantically incomplete at the project endpoint. Those cutoffs are open mathematical obligations, not damaged files.

## Completed historical and generated records

The following files were fully reread, marked at both boundaries, renamed `_done`, and made inert or retained as exact-scope historical records:

- `status_done.json` — generated scheduler status; verification remained `NOT_RUN`;
- `packet_done.json` and `packet_done.md` — generated packet copies reduced to canonical dossier/register pointers; verification remained `NOT_RUN`;
- `H0108Audit_done.lean` — three-line declaration probe, now an inert archival comment;
- `check-contract-bridges_done.py` — former local Lean/hash script, now inert and forbidden as an execution route;
- `h0108-local-audit_done.txt` — historical declaration audit;
- `h0108-revision-comparison_done.txt` — historical source-revision comparison;
- `finite-front-lean-receipt_done.txt` — historical exact-target Lean receipt; its existing hashes were preserved and not recomputed.

The former unmarked paths were removed only after the `_done` records were created. None of these records establishes current-branch verification.

## Retained Lean source

### Three-dimensional contracts and comparison obstructions

Retain `EuclideanContract3D.lean`, `PeriodicContract3D.lean`, `H0108DimensionalBridge.lean`, `FiniteFrontTransfer.lean`, `FourierMomentBounds.lean`, `LocalizedDatum.lean`, `NonlinearComparison.lean`, `VorticityComparison.lean`, `WeakMomentum.lean`, and `TimeTrace.lean`.

Their strongest current cutoffs are:

1. the literal-to-dimensional Euclidean reconstruction still requires compact-window moment or Bessel-weighted Fourier hypotheses;
2. the finite-endpoint argument forces divergence of a localized vorticity-test deficit but does not bound it;
3. the scalar time-trace lemma is not assembled into equality of selected velocity representatives and the full native contract;
4. neither physical domain-transfer implication is proved.

### Low-dimensional and planar route

Retain `LowDimTransfer.lean` and the thirteen `Planar*.lean` modules. `PlanarPeriodicRestart.lean` reaches `planar_NSE_B`. The whole-plane branch ends at weak velocity/stress and distributional-Laplacian control; it does not yet construct the native classical pair or all compact-window Fourier moments required for `AllDimensions.NSE_A 2 ν`.

## Retained research notes

Retain the human-authored Markdown records, including `notes.md`, the dimension-two and dimension-three analyses, comparison/pressure/uniqueness notes, continuation notes, and the time-trace note. They are mathematical arguments and obstruction analyses, not current Lean receipts.

## Historical evidence still pending

`combined-lean-receipt.txt` remains unmarked until its full evidence body is reread in this retirement phase. The completed receipts are `finite-front-lean-receipt_done.txt`, `h0108-local-audit_done.txt`, and `h0108-revision-comparison_done.txt`. `TimeTrace.lean` has no compiler receipt in this directory.

## Migration rule

Do not delete this directory merely because `D1-TRANSFER_done.txt` exists. A later migration must:

1. choose a stable destination for every retained Lean module and human-authored note;
2. preserve local import relationships or update every consumer;
3. preserve historical receipts as historical evidence only;
4. keep each semantic cutoff explicit rather than presenting it as a proved transfer theorem;
5. use an explicitly assigned native E-worker if compilation is requested;
6. finish the file-by-file `_done` protocol before deleting the directory.

No work-pass, final certification, database admission, or published binary is asserted by this file.
