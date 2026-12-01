# Versioned Library source cutouts — Batch 59

Two formerly unresolved endpoint sources have been recovered from exact versioned Library objects.

## `!=!` C1 — NSE-A / NSE-B obstruction reduction

`NSEABReduction.lean` was recovered as Library file `file_0000000039f88210bb5e4ca0cb74beba`, version `1`, read in full, and copied to a native repository path. It contains:

```lean
theorem equivalence_iff_obstruction_transfer (ν : ℝ) (hν : 0 < ν) :
    (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν) ↔
      (WholeSpaceObstruction ν ↔ PeriodicObstruction ν)
```

Its three direct imports are present at the exact intended Methboke base `fb78468d9a9e3b6586b06b3461d485a4127a37e3`. The source file itself was not found in that Git commit, so its provenance remains explicitly Library-based.

## `!=!` C2 — arithmetic Emperor identity

`AnalyticalEmporerIdentity.lean` was recovered from Library archive `Modified-NSE-4330-v2.zip`, file `file_000000005dd881f4a0f1e42ed9fb77e0`, version `1`, and copied to a native repository path. The exact archive also contains the complete 16-file internal `Emperor` dependency slice; every member was read statically and indexed without duplicating all sixteen files in GitHub.

Its ten external `SingularClosure` module paths are present at Methboke `fb78468d9a9e3b6586b06b3461d485a4127a37e3`. The archive README identifies an existing completed NSEAB base project, but the archive does not independently pin its Mathlib checkout.

## Boundary

These are exact source-recovery and indexing results. No Lean or Lake execution, kernel audit, theorem-level axiom audit, import-closure pass, binary publication, or new hash computation was performed.

[Machine-readable register](LIBRARY_SOURCE_CUTOUTS.json) · [Current extraction status](CURRENT_EXTRACTION.md)
