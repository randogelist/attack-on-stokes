# Montgomery theorem package

**Branch:** `main`  
**Lean:** `4.33.0`  
**Lake target:** `+MontgomeryTheoremPackage:leanArts`  
**Native worker used for work checks:** `leaner-e-01`

This standalone package contains the conditional Lean declaration for the
ordinary sharp Montgomery maximal-PNT law used by the repository's AM128
program.

## Enumerated Spine layout

The public root imports [`MontgomeryTheoremPackage/Spine/Main.lean`](MontgomeryTheoremPackage/Spine/Main.lean).
The detailed dependency map is in
[`MontgomeryTheoremPackage/Spine/README.md`](MontgomeryTheoremPackage/Spine/README.md).

```text
AX01  AX01_AHVRPNT
AX02  AX02_RH
WA01  WA01_MONTGOMERY_UNIFORM_BOUNDARY
WA02  WA02_MONTGOMERY_POSITIVE_RECURRENCE
WA03  WA03_MONTGOMERY_NEGATIVE_RECURRENCE
```

The public assumption names remain semantic and unchanged:

```text
WA_MONTGOMERY_UNIFORM_BOUNDARY
WA_MONTGOMERY_POSITIVE_RECURRENCE
WA_MONTGOMERY_NEGATIVE_RECURRENCE
```

## Public declaration

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
```

Dependency signature:

```text
AX01: AX_AHVRPNT
+ AX02: AX_RH
+ WA01: WA_MONTGOMERY_UNIFORM_BOUNDARY
+ WA02: WA_MONTGOMERY_POSITIVE_RECURRENCE
+ WA03: WA_MONTGOMERY_NEGATIVE_RECURRENCE
------------------------------------------------
MontgomeryMaximalPNT psi
```

The package does not prove the frozen hypotheses, the analytic WA providers, or
the Montgomery conjecture. A native work pass remains source-revision-bound and
is not final certification, database admission, or theorem-binary publication.

The canonical paper-level architecture remains in `../montgomery/`.
