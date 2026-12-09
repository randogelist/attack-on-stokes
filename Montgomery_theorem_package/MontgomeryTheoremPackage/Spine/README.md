# Montgomery declaration spine

The public target remains:

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
```

The spine is split by dependency class:

```text
Core.lean
AX_AHVRPNT/SUB_PACKAGE_MAIN.lean
AX_RH/SUB_PACKAGE_MAIN.lean
WA_MONTGOMERY_UNIFORM_BOUNDARY/SUB_PACKAGE_MAIN.lean
WA_MONTGOMERY_POSITIVE_RECURRENCE/SUB_PACKAGE_MAIN.lean
WA_MONTGOMERY_NEGATIVE_RECURRENCE/SUB_PACKAGE_MAIN.lean
Receiver.lean
Main.lean
```

`AX_` folders contain the two frozen accepted project hypotheses. `WA_` folders
contain exact A-Tierable work assumptions which remain open and are not promoted
to accepted AX inputs. `Receiver.lean` performs only the logical assembly.

The folder layout is source organization, not evidence that AHVRPNT, RH, the WA
providers, or the Montgomery conjecture have been proved.
