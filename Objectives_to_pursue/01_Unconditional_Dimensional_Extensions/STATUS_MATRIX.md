# Status matrix · unconditional dimensional extensions

Status in this file is architectural. It does not replace theorem-level evidence.

## Symbols

| Symbol | Meaning |
|---|---|
| `P` | on-paper unconditional derivation exists |
| `S` | standard theorem, still requiring exact native realization |
| `N` | native type/norm/model formalization open |
| `C` | conditional reduction available |
| `O` | principal analytical frontier open |
| `—` | not the purpose of this package |

## Common substrate

| ID | Target | d=2 | d=3 | d=4 | d≥5 | Current boundary |
|---|---|:---:|:---:|:---:|:---:|---|
| U00 | `DIMENSIONAL_NATIVE_CONTEXT` | N | N | N | N | unify data, solutions, gauges and horizons |
| U01 | `DIMENSIONAL_SMOOTH_SOLENOIDAL_FOURIER_CORE` | P/N | P/N | P/N | P/N | whole-space `Schwartz ↪ H∞∩L²` adapter separate |
| U02 | `DIMENSIONAL_FIXED_GAUSSIAN_ON_C_INF_SIGMA_0` | P/N | P/N | P/N | P/N | fixed law only; no regularity mass claim |
| U03 | `DIMENSIONAL_SMOOTH_MAXIMAL_CLASSICAL_FRONT` | S/N | S/N | S/N | S/N | d=2 globality is a separate specialization |
| U04 | `DIMENSIONAL_GLOBAL_CUTOFF_REFERENCE` | P/N | P/N | P/N | P/N | Euclidean band cutoff is not finite rank |
| U05 | `DIMENSIONAL_CRITICAL_STOKES_ESTIMATES` | P/N | P/N | P/N | P/N | low frequencies explicit on `Rᵈ` |
| U06 | `DIMENSIONAL_CUTOFF_RESIDUAL_SUPPRESSION` | P/N | P/N | P/N | P/N | torus and Euclidean tail lemmas separate |
| U07 | `DIMENSIONAL_FOURIERMAN_ACTION_DICHOTOMY` | P/N | P/N | P/N | P/N | characterizes `D_T`; does not prove `D_T=S` |
| U08 | `DIMENSIONAL_FOURIERMAN_SECTIONS` | P/N | P/N | P/N | P/N | witness-cost matching still required |
| U09 | `DIMENSIONAL_GGH_SECTIONED_ISOMORPHISM` | P/N | P/N | P/N | P/N | only the already regular domain |
| U10 | `DIMENSIONAL_GGH_HORIZON_COMPATIBILITY` | P/N | P/N | P/N | P/N | selected global witness-model adapter open |

## Independent reductions

| ID | Target | Status | What remains outside the conclusion |
|---|---|---|---|
| U11 | `DIMENSIONAL_WEIGHTED_NET_TAIL_CHARACTERIZATION` | P/N | universal grouped-charge estimate |
| U12 | `DIMENSIONAL_ACTION_EVENT_IDENTITY` | P/N | fixed-law probability-one estimate |
| U13 | `DIMENSIONAL_GGH_EHRENFEST_ALTERNATIVE` | C/N | actual accessible endpoint witness |
| U14 | `DIMENSIONAL_MAJOR_MAJOR_WINDOW_REDUCTION` | C/N | coverage and selected realization |

## Native adapters

| ID | Target | Status | Required closure |
|---|---|---|---|
| U15 | native type/norm/cutoff adapters | O | exact project types and Fourier conventions |
| U16 | native QFA grouped-charge comparison | O | compare proposed net charge to registered grouped charge |
| U17 | selected global GGH-model identification | partial/O | identify compatible physical windows with selected witness type |

## Checkpoint extensions

| ID | Package | T² | R² | T³ | R³ | T⁴ | R⁴ | d≥5 | Boundary |
|---|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|---|
| U18 | complete d=2 package | P/N | P/N | — | — | — | — | — | native assembly and selected GGH realization |
| U19 | QFB tails | P/N | P/N | source/N | O | O | O | O | d>4 needs new high-frequency tail input |
| U20 | Weak Fourierman | P/N | P/N | P/N | P/N | P/N | P/N | P/N | consumes same-domain QFB tail |
| U21 | Measureman foundations | P/N | P/N | P/N | P/N | P/N | P/N | P/N | regularity probability is not supplied in d≥3 |
| U22 | forced FDSN | P/N | P/N | P/N | P/N | P/N | partial/O | partial/O | cylinder comparison and pure `Rᵈ` finite-energy lift |
| U23 | domain-equivalence reductions | P/N | P/N | P/N | P/N | P/N | P/N | P/N | physical transfers remain frontier claims |
| U24 | Strong Measureman assembly | C/N | C/N | C/N | C/N | C/N | C/N | C/N | fixed-law coverage + selected realization open |

## Quarantined frontier claims

| ID | Claim | Status | Why quarantined |
|---|---|---|---|
| DL18 | fixed-law coverage on every finite window | O | would imply almost-sure regularity in the selected law |
| DL19 | physical cross-domain obstruction transfer | O | logical reduction does not construct target witness |
| DL20 | universal global section exhaustion / M7 | O | equivalent to universal exact-data admission |
| DL21 | actual M8 obstruction witness | O | endpoint law does not construct an endpoint |
| DL22 | remote compilation, audit and certification | not run for this roadmap | evidence stage, not mathematics |

## First closure criterion

The first major structural milestone is reached when U00–U10 have exact native statements for both domains at each fixed dimension and the following theorem is available without M7:

```text
GGH_SECTIONED_REGULAR_DOMAIN_ALL_DIMENSIONS
```

Its conclusion must be exactly:

```text
selected finite-horizon GGH readout quotient ≃ already regular smooth data D_T
```

not universal smooth-data regularity.
