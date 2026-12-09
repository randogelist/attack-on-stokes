# Montgomery theorem package

**Branch:** `main`  
**Lean:** `4.33.0`  
**Lake target:** `+MontgomeryTheoremPackage:leanArts`  
**Assigned native worker for the first check:** `leaner-e-01`

This package contains the first standalone Lean declaration for the ordinary
sharp Montgomery maximal-PNT law used by the repository's AM128 program.

The source defines the normalized error

```text
(psi(x) - x) / (sqrt(x) * (log log log x)^2)
```

and encodes exact epsilon/cofinal versions of its limsup and liminf statements.
The theorem

```text
MontgomeryTheoremPackage.MONTGOMERY_MAXIMAL_PNT
```

is a conditional receiver with this dependency signature:

```text
AX_AHVRPNT
+ AX_RH
+ WA_MONTGOMERY_UNIFORM_BOUNDARY
+ WA_MONTGOMERY_POSITIVE_RECURRENCE
+ WA_MONTGOMERY_NEGATIVE_RECURRENCE
------------------------------------------------
MontgomeryMaximalPNT psi
```

`AX_` denotes frozen accepted hypotheses. `WA_` denotes exact A-Tierable work
assumptions that are not proved by this package. The package does not claim the
Montgomery conjecture, the analytic WA providers, final certification, database
admission, or theorem-binary publication.

The canonical paper-level architecture remains in `../montgomery/`.
