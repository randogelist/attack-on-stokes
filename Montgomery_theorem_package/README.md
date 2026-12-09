# Montgomery theorem package

**Branch:** `main`  
**Lean:** `4.33.0`  
**Lake target:** `+MontgomeryTheoremPackage:leanArts`  
**Native worker previously used for source-bound work checks:** `leaner-e-01`

This standalone package contains conditional Lean declarations for the ordinary
sharp Montgomery maximal-PNT law used by the repository's AM128 program.

## Enumerated Spine

The public root imports [`MontgomeryTheoremPackage/Spine/Main.lean`](MontgomeryTheoremPackage/Spine/Main.lean).
The detailed map and machine index are:

```text
MontgomeryTheoremPackage/Spine/README.md
MontgomeryTheoremPackage/Spine/ENDPOINTS.json
```

Dependency classes:

```text
AX01  AX01_AHVRPNT
AX02  AX02_RH
WA01  WA01_MONTGOMERY_UNIFORM_BOUNDARY
WA02  WA02_MONTGOMERY_POSITIVE_RECURRENCE
WA03  WA03_MONTGOMERY_NEGATIVE_RECURRENCE
WX01  WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER
WX02  WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER
WX03  WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER
```

## Conditional chains

The exact AX/WA receiver is:

```text
AX01 + AX02 + WA01 + WA02 + WA03
--------------------------------
MontgomeryMaximalPNT psi
```

The provider-level AX/WX receiver is:

```text
AX01 + AX02 + WX01 + WX02 + WX03
  -> WA01 + WA02 + WA03
  -> MontgomeryMaximalPNT psi
```

Public declarations:

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
MontgomeryTheoremPackage.MONTGOMERY_AX_WX_CONDITIONAL_CLOSURE
```

`AX_` denotes frozen accepted hypotheses. `WA_` denotes exact A-Tierable open
obligations. `WX_` denotes unresolved provider routes whose internal mechanism
is not formalized as an A-Tierable theorem here.

The package does not prove the frozen hypotheses, the analytic WA obligations,
any WX provider mechanism, or the Montgomery conjecture. A native work pass is
source-revision-bound and is not final certification, database admission, or
theorem-binary publication.

The canonical paper-level architecture remains in `../montgomery/`.

## Active singular-root architecture

The strongest ordinary B-Tier architecture is now:

```text
AX02_RH
+ WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
-------------------------------------------------
MONTGOMERY_MAXIMAL_PNT
```

WA04, proposed WA05, WA01--WA03, and WX01--WX03 are retained as derived
or compatibility interfaces. The currently compiled AX/WX receiver remains
historical compatibility source until the real Gibbs packet model and the
transports WA07 -> WA04 and WA07 -> WA05 are formalized.
