# Montgomery declaration spine

The public targets are:

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
MontgomeryTheoremPackage.MONTGOMERY_AX_WX_CONDITIONAL_CLOSURE
```

Machine index: [`ENDPOINTS.json`](ENDPOINTS.json).

## Enumerated dependency spine

| Number | Folder | Classification | Role |
|---|---|---|---|
| AX01 | `AX01_AHVRPNT/` | frozen accepted hypothesis | AHVRPNT carrier |
| AX02 | `AX02_RH/` | frozen accepted hypothesis | Riemann hypothesis |
| WA01 | `WA01_MONTGOMERY_UNIFORM_BOUNDARY/` | exact A-Tierable work assumption | both eventual sharp boundary inequalities |
| WA02 | `WA02_MONTGOMERY_POSITIVE_RECURRENCE/` | exact A-Tierable work assumption | positive cofinal extrema |
| WA03 | `WA03_MONTGOMERY_NEGATIVE_RECURRENCE/` | exact A-Tierable work assumption | negative cofinal extrema |
| WX01 | `WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER/` | unresolved non-A-Tierable provider contract | supplies WA01 |
| WX02 | `WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER/` | unresolved non-A-Tierable provider contract | supplies WA02 |
| WX03 | `WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER/` | unresolved non-A-Tierable provider contract | supplies WA03 |

## Formal closure chain

```text
AX01 + AX02 + WX01 + WX02 + WX03
                  |
                  v
             WA01 + WA02 + WA03
                  |
                  v
        MONTGOMERY_MAXIMAL_PNT
```

Lean declarations:

```text
montgomery_wx_to_wa_chain
montgomery_ax_wx_chain
MONTGOMERY_AX_WX_CONDITIONAL_CLOSURE
```

Assembly order:

```text
Core.lean
AX01_AHVRPNT/SUB_PACKAGE_MAIN.lean
AX02_RH/SUB_PACKAGE_MAIN.lean
WA01_MONTGOMERY_UNIFORM_BOUNDARY/SUB_PACKAGE_MAIN.lean
WA02_MONTGOMERY_POSITIVE_RECURRENCE/SUB_PACKAGE_MAIN.lean
WA03_MONTGOMERY_NEGATIVE_RECURRENCE/SUB_PACKAGE_MAIN.lean
Receiver.lean
WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER/SUB_PACKAGE_MAIN.lean
WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER/SUB_PACKAGE_MAIN.lean
WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER/SUB_PACKAGE_MAIN.lean
AXWXReceiver.lean
Main.lean
```

`WX01`--`WX03` are intentionally opaque provider contracts. They make the
conditional chain formally expressible without pretending that the underlying
analytic, spectral, or Diophantine mechanisms have become A-Tierable. The
numbering is organizational and establishes no mathematical provider.
