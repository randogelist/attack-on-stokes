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
├── 03_Frontier_Quarantine/
│   └── README.md
└── 04_Dimension_Packets/
    ├── D02/README.md
    ├── D03/README.md
    ├── D04/README.md
    └── D05_PLUS/README.md
```

## Reading order

1. [`README.md`](README.md) — complete mathematical roadmap, U00–U24.
2. [`STATUS_MATRIX.md`](STATUS_MATRIX.md) — current paper/native status by package.
3. [`00_Common_Substrate`](00_Common_Substrate/README.md) — U00–U14.
4. [`01_Native_Adapters`](01_Native_Adapters/README.md) — U15–U17.
5. [`02_Checkpoint_Extensions`](02_Checkpoint_Extensions/README.md) — U18–U24.
6. [`04_Dimension_Packets`](04_Dimension_Packets/D02/README.md) — dimension-specific ordering.
7. [`03_Frontier_Quarantine`](03_Frontier_Quarantine/README.md) — statements that must not be smuggled into unconditional packages.
8. [`NEXT_BATCH.md`](NEXT_BATCH.md) — first concrete theorem-construction batch.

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
- `PREPARED`: exact Lean candidate/source prepared by static inspection.
- `REMOTE-PASS`: exact source compiled on an explicitly assigned WSL-Leaner worker.
- `AXIOM-AUDITED`: theorem-level dependency/axiom evidence recorded.
- `CERTIFIED`: final project certification, distinct from a work pass.
- `OPEN`: analytical or native obligation unresolved.

A later status never follows from an earlier one without its own evidence record.
