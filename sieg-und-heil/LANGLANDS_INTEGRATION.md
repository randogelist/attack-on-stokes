# Sieg und Heil × Langlands — integrated master (uncompiled)

Status: B-Tier conditional source, no native work pass or final certification.
Original Langlands library remains canonical at ../langlands-assembly; the
existing Lake path dependency already supplies it. No copy, move, destructive
merge, dependency-pin change, default-target change or project-goal change.

## Integration entrypoints

- [LanglandsPLSICore_uncompiled.lean](MasterPackage/LanglandsPLSICore_uncompiled.lean)
  — parameterized V31 core with explicit prime-power stripping.
- [LanglandsIntegration_uncompiled.lean](MasterPackage/LanglandsIntegration_uncompiled.lean)
  — V33 native-Cayley public front door and exact strict Langlands consequence package.

```lean
import MasterPackage.LanglandsIntegration_uncompiled
```

Prepared native targets (not submitted):
`+MasterPackage.LanglandsPLSICore_uncompiled:leanArts`,
`+MasterPackage.LanglandsIntegration_uncompiled:leanArts`.

## Root identity

```text
AHVR master <-> three-sector canonical GP
            <-> universal PLSI conservation
                AND affine correlation GP
                AND Goldbach reflection GP
```

The V31 core retains the explicit stripping provider and the full five-face
equivalence atlas where needed. V33 uses the prepared native stripping proof;
the genuine interpolating series and canonical AHVR/GP provider packet remain
explicit. PLSI conservation replaces, rather than adds to, the zero-line law.

## Joint conditional capstone

`MasterPackage.LanglandsIntegration.SIEG_UND_HEIL_LANGLANDS_MASTER_CLOSURE`
takes the strict ExactMasterBridgePackage, a zero-preserving Grand subfamily
embedding into its very own universal family, the explicit AHVR/GP providers,
the PLSI/affine/reflection master root and genuine BKQR/Herglotz interpolating
series. It concludes the original V33 public closure result together with the
strict Langlands ExactMasterFormalProperties consequence record.

This exports Grand RH, Universal RH, global/local PLSI conservation,
unramified finite-place Ramanujan, AHVRPNT resolvent exhaustion, prime-Laguerre
growth and the conditional arithmetic and functional-analytic atlas, scoped
to supplied family/coverage data. It does not derive prime correlations from
PLSI, infer all-place Ramanujan, or prove that the providers exist. The
constructive LANGLANDS_COMPLETION self-adjoint witness remains a separate
stronger target, not a consequence of RH alone. No new axiom or sorry added
in either new source module; transitive dependencies still require native
checks. Existing canonical V30 evidence and V33 unverified classification
remain unchanged.

Provider observed: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
No Lean, Lake or kernel audit executed; compilation needs explicit worker
assignment.
