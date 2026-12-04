# Canonical MMSM B-Tier tree

```text
Case = (finite d ≥ 2, Ω ∈ {Tᵈ,Rᵈ})
Law  = one μ(d,Ω), fixed before ν, horizon and budget

COMMON
  fixed law
  completed measurable admission
  exact selected readout soundness
        │
        ▼
NATIVE REPRESENTATION
  M4 Stokes graph
    → M3 physical exactness
    → M1/M2 regular-domain quotient
    → compatible global selected model
        │
        ├───────────── WINDOW ROUTE
        │               finite chart sections
        │               trace-preserving restriction
        │               all-window mass
        │               exact or null-gap realization
        │
        └───────────── ACTION ROUTE
                        physical cutoff criterion
                        fixed-law action estimate
                        ordinary regularity has full mass
                        regular-trace lift has null gap
        │
        ▼
CELL FRONTIER
  admitted ⊆ regular
  μ(admitted) = 1
        │
        ▼
UNIVERSAL ASSEMBLY
  every d ≥ 2
  both domains
  every ν > 0
        │
        ▼
MMSM
```

## Lean modules

```text
BTierLeanTreeMirror.lean
├── BTierLeanTreeMirror.Core           abstract node index
├── BTierLeanTreeMirror.Native         native and Mejor contracts
├── BTierLeanTreeMirror.Routes         abstract alternative routes
├── BTierLeanTreeMirror.Assembly       abstract all-cell capstone
├── BTierLeanTreeMirror.MMSM
│   ├── MMSM.Core                      model and common measure logic
│   ├── MMSM.Windows                   merged E1–E3
│   ├── MMSM.Actions                   merged E4
│   └── MMSM.Frontier                  merged E5–E6
└── BTierLeanTreeMirror.SourceMap      provenance and path map
```

## Lateral branches

```text
M5/M6 geometry ──► DU/EH ──► M7 universal coverage or M8 endpoint witness
QFB/Fourierman ──► possible action providers
Domain transfer ─► optional reuse between cells
M9/M10 forced theory ─► separate theorem family
M11 threshold comparison ─► optional comparison only
```

None of these lateral branches is silently inserted into the MMSM frontier.
