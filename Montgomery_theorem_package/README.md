# Montgomery theorem package

**Branch:** `main`  
**Lean:** `4.33.0`  
**Lake target:** `+MontgomeryTheoremPackage:leanArts`  
**Native worker used for work checks:** `leaner-e-01`

This standalone package contains the conditional Lean declaration for the
ordinary sharp Montgomery maximal-PNT law used by the repository's AM128
program.

## Spine layout

The public root imports [`MontgomeryTheoremPackage/Spine/Main.lean`](MontgomeryTheoremPackage/Spine/Main.lean).
The detailed dependency map is in
[`MontgomeryTheoremPackage/Spine/README.md`](MontgomeryTheoremPackage/Spine/README.md).

Frozen inputs are organized in AX folders:

```text
MontgomeryTheoremPackage/Spine/AX_AHVRPNT/
MontgomeryTheoremPackage/Spine/AX_RH/
```

The exact but unproved A-Tierable frontier remains separately organized in WA
folders, preserving the project's AX/WA distinction.

## Public declaration

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
```

Dependency signature:

```text
AX_AHVRPNT
+ AX_RH
+ WA_MONTGOMERY_UNIFORM_BOUNDARY
+ WA_MONTGOMERY_POSITIVE_RECURRENCE
+ WA_MONTGOMERY_NEGATIVE_RECURRENCE
------------------------------------------------
MontgomeryMaximalPNT psi
```

The package does not prove the frozen hypotheses, the analytic WA providers, or
the Montgomery conjecture. A native work pass remains source-revision-bound and
is not final certification, database admission, or theorem-binary publication.

The canonical paper-level architecture remains in `../montgomery/`.
