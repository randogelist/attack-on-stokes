# Irrationality-operator

The active research target is **FDSN_OZDI_TRANSFER**: derive universal
algebraic independence of the odd-zeta derivative values from the existing
FDSP2/FDSN arithmetic foundation, without CX_01. OZDI is the immediate
terminal consumer of this transfer. Classical Schanuel remains a later,
separate downstream research objective.

## Active target: FDSN_OZDI_TRANSFER

- [FDSN_OZDI_TRANSFER/README.md](FDSN_OZDI_TRANSFER/README.md) — mathematical
  architecture, arithmetic encoding, and numerical-evaluation gap.
- [FDSN_OZDI_TRANSFER/FDSN_OZDI_TRANSFER_B-TIER.txt](FDSN_OZDI_TRANSFER/FDSN_OZDI_TRANSFER_B-TIER.txt)
  — active endpoint register and WX count.

Frozen target:

```
FDSP2_HYPERTRANSCENDENCE
        ↓
FDSN_ARITHMETICS
        ↓
FDSN_OZDI_TRANSFER
        ↓
OZDI.Statement
```

CX_01 is explicitly excluded as a premise. The required analytic evaluation
faithfulness must be derived from the FDSP2/FDSN structure and independently
proved analytic facts.

## Supporting foundation: FDSN_ARITHMETICS

- [FDSN_ARITHMETICS/README.md](FDSN_ARITHMETICS/README.md) — prime-coordinate
  derivations, algebraic-independence criterion, FDSP2 application, and
  relative-rank consequence.
- [FDSN_ARITHMETICS/main.lean](FDSN_ARITHMETICS/main.lean) — canonical Lean
  entry point.
- [FDSN_ARITHMETICS/PRELEAN_AUDIT.md](FDSN_ARITHMETICS/PRELEAN_AUDIT.md)
  — source and evidence audit.
- Lake target: `FdsnArithmetics`, opt-in and excluded from defaults.

FDSN_ARITHMETICS has a request-bound native work pass on its submitted source
revision. That result supports the arithmetic foundation but does not prove
the numerical evaluation transfer.

## Parent foundation: FDSP2_HYPERTRANSCENDENCE

- [FDSP2_HYPERTRANSCENDENCE/README.md](FDSP2_HYPERTRANSCENDENCE/README.md)
- [FDSN_ARITHMETICS prime derivation system](FDSP2_HYPERTRANSCENDENCE/Spine/PRIME_DERIVATION_SYSTEM.md)

The prime-coordinate mechanism supplies derivations, coefficient
extraction, and algebraic-independence detection in the Dirichlet-convolution
algebra.

## Immediate numerical target: OZDI

The exact receiver statement is
[OZDI/Spine/Receiver.lean](../BKQRH_OZI/OZDI/Spine/Receiver.lean).
It defines the numerical family
`iteratedDeriv m riemannZeta (2*k+3)` and the target
`OZDI.Statement`.

The central distinction is that algebraic independence of Dirichlet-series
germs does not imply algebraic independence of their values at s=0. A
nonzero analytic function can vanish at a point. The active transfer target
must close this evaluation gap without assuming injectivity of the
evaluation character, since that would already be OZDI.

## Later downstream objective: classical Schanuel

- [SCHANUEL/README.md](SCHANUEL/README.md) — frozen classical statement.
- [SCHANUEL/Statement.lean](SCHANUEL/Statement.lean) — exact proposition
  interface.
- [SCHANUEL/Spine/](SCHANUEL/Spine/) — universal arbitrary-tuple research.

Classical Schanuel is not part of the current FDSN_OZDI_TRANSFER acceptance
criterion. Its existing source and dependency architecture are retained.

## Frozen supporting bridge package

[FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER](FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER/README.md) is frozen at the S01–S08 architecture level. It specifies the FDSP₂ → GP derived-measure → matrix HVR → pole-filtration/tail-rank → Royal Court full-carrier independence chain. Its classification is A-Tierable-potential; no S01–S08 endpoint is promoted to AX/BX or native-verified by the freeze. Differential-field transfer remains outside the package. The package does not change the active FDSN_OZDI_TRANSFER target or the repository-wide MMSM project goal.

## Other supporting programs

| Directory | Role |
|---|---|
| `FDSP2_ANALYTIC_FOUNDATION` | Analytic specialization support |
| `FDSP2_CLASSICAL_SCHANUEL_MATCH` | Restricted lower bound on FDSP2 branch tuples |
| `PARTIAL_SCHANUEL` | Historical conditional Ax/excess-one route |
| `PARTIAL_PARTIAL_SCHANUEL` | Optional stronger paired-independence route |
| `FRONTDOOR_SPECIALISATION_2` | Shared FDSP2 construction and definitions |

## Package configuration

- Toolchain: Lean 4.33.0.
- Lake configuration: [lakefile.toml](lakefile.toml).
- Default targets remain unchanged.
- No existing Lean module paths were moved.
- The repository-wide project goal remains governed by
  [../PROJECT_GOAL.txt](../PROJECT_GOAL.txt); this target change is scoped to
  the Irrationality-operator research program.
