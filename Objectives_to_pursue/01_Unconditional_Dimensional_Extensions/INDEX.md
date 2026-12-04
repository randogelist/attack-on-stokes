# Unconditional dimensional extensions · navigation

**Branch:** `main`  
**Macro target:** `GGH_REGULAR_REPRESENTATION`  
**Tier:** B-Tier roadmap and native formalization plan

This directory separates the dimensional program into theorem packages that can be pursued independently, with explicit domain and dimension scope.

## Directory map

```text
01_Unconditional_Dimensional_Extensions/
├── README.md
├── INDEX.md
├── STATUS_MATRIX.md
├── NEXT_BATCH.md
├── OBJECTIVES.json
├── 00_Common_Substrate/
│   └── README.md
├── 01_Native_Adapters/
│   └── README.md
├── 02_Checkpoint_Extensions/
│   └── README.md
├── 04_Dimension_Packets/
│   ├── D02/README.md
│   ├── D03/README.md
│   ├── D04/README.md
│   └── D05_PLUS/README.md
└── 05_Static_Theorem_Contracts/
    ├── README.md
    ├── ANCHOR_MAP.md
    ├── CONTRACTS.json
    ├── U00_NATIVE_CONTEXT.md
    ├── U01_FOURIER_CORES.md
    ├── U02_GAUSSIAN_LAWS.md
    ├── U03_MAXIMAL_FRONTS.md
    └── U04_CUTOFF_REFERENCES.md
```

The former `03_Frontier_Quarantine` folder was reread and retired. Its content
is retained in Part V of `README.md`, the `quarantined_frontiers` entries of
`OBJECTIVES.json`, and the canonical [`MMSM endpoint register`](../../endpoints/MMSM_ENDPOINTS.md).

## Reading order

1. [`README.md`](README.md) — complete mathematical roadmap, U00–U24, including the quarantined frontier dispositions in Part V.
2. [`STATUS_MATRIX.md`](STATUS_MATRIX.md) — current paper/native status by package.
3. [`00_Common_Substrate`](00_Common_Substrate/README.md) — U00–U14.
4. [`05_Static_Theorem_Contracts`](05_Static_Theorem_Contracts/README.md) — exact source-facing contracts currently frozen for U00–U04.
5. [`01_Native_Adapters`](01_Native_Adapters/README.md) — U15–U17.
6. [`02_Checkpoint_Extensions`](02_Checkpoint_Extensions/README.md) — U18–U24.
7. [`04_Dimension_Packets`](04_Dimension_Packets/D02/README.md) — dimension-specific ordering.
8. [`MMSM_ENDPOINTS.md`](../../endpoints/MMSM_ENDPOINTS.md) — canonical provider and lateral-frontier boundary for Strong Measureman.
9. [`NEXT_BATCH.md`](NEXT_BATCH.md) — first concrete theorem-construction batch.

## Current static-contract frontier

The first source-facing contract packet now freezes:

```text
U00  native contexts and scope tags
U01  periodic/Euclidean Fourier cores and the Schwartz-to-H∞ adapter
U02  fixed full-support Gaussian laws
U03  maximal fronts and independent d=2 globality
U04  periodic Galerkin and Euclidean Friedrichs reference families
```

These contracts remain below `PREPARED`: no corresponding Lean source has yet
been claimed as complete or remotely compiled.

## Package classes

### Unconditional structural theorem

Proved from the displayed hypotheses in the same dimension and domain. It may characterize the regular set without asserting that all data are regular.

### Native adapter

Identifies a standard analytical object with the exact project type, norm, cutoff, pressure gauge, or witness model. An analytical proof is not complete for the project until this adapter is explicit.

### Conditional reduction

A theorem whose assumptions name the remaining analytical input. This may be fully Lean-provable without proving the input.

### Frontier claim

Universal coverage, an actual obstruction witness, a cross-domain physical transfer, or a full-measure regularity estimate. These remain outside the unconditional substrate until independently proved.

## Construction rule

Work bottom-up inside each package:

```text
native objects
→ estimates
→ characterization
→ representation
→ horizon assembly
→ checkpoint theorem
```

Then perform root assembly only after each imported theorem has matching scope and evidence.

## Evidence rule

Use the following status vocabulary:

- `ON-PAPER`: mathematical derivation exists, no native Lean evidence claimed.
- `STATIC-CONTRACT`: exact source-facing scope and target frozen in Markdown/JSON.
- `PREPARED`: exact Lean candidate/source prepared by static inspection.
- `REMOTE-PASS`: exact source compiled on an explicitly assigned WSL-Leaner worker.
- `AXIOM-AUDITED`: theorem-level dependency/axiom evidence recorded.
- `CERTIFIED`: final project certification, distinct from a work pass.
- `OPEN`: analytical or native obligation unresolved.

A later status never follows from an earlier one without its own evidence record.
