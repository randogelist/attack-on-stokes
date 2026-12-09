# Montgomery declaration spine

The public target remains:

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
```

## Enumerated dependency spine

| Number | Folder | Classification | Role |
|---|---|---|---|
| AX01 | `AX01_AHVRPNT/` | frozen accepted hypothesis | AHVRPNT carrier |
| AX02 | `AX02_RH/` | frozen accepted hypothesis | Riemann hypothesis |
| WA01 | `WA01_MONTGOMERY_UNIFORM_BOUNDARY/` | exact A-Tierable work assumption | both eventual sharp boundary inequalities |
| WA02 | `WA02_MONTGOMERY_POSITIVE_RECURRENCE/` | exact A-Tierable work assumption | positive cofinal extrema |
| WA03 | `WA03_MONTGOMERY_NEGATIVE_RECURRENCE/` | exact A-Tierable work assumption | negative cofinal extrema |

Assembly order:

```text
Core.lean
AX01_AHVRPNT/SUB_PACKAGE_MAIN.lean
AX02_RH/SUB_PACKAGE_MAIN.lean
WA01_MONTGOMERY_UNIFORM_BOUNDARY/SUB_PACKAGE_MAIN.lean
WA02_MONTGOMERY_POSITIVE_RECURRENCE/SUB_PACKAGE_MAIN.lean
WA03_MONTGOMERY_NEGATIVE_RECURRENCE/SUB_PACKAGE_MAIN.lean
Receiver.lean
Main.lean
```

`AX01` and `AX02` are frozen project hypotheses. `WA01`--`WA03` are exact
A-Tierable interfaces which remain open and are not promoted to accepted AX
inputs. `Receiver.lean` performs only the logical assembly.

The numbering is organizational. It does not establish AHVRPNT, RH, any WA
provider, or the Montgomery conjecture.
