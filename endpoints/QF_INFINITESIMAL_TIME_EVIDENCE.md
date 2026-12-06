# QF infinitesimal-time native evidence ledger

## Scope

This ledger records the native work-check batch for the infinitesimal-QF bridge
network. It does not promote a native work check to final certification,
database admission, or publication.

- Source repository: `randogelist/attack-on-stokes`
- Source branch: `main`
- Exact source commit under test: `629af800a7277ff6b51faf4789d730a08ae3b4f5`
- Package: `B-Tier-Lean-Tree-Mirror`
- Scheduler: `randogelist/test/main`
- Execution class: native Debian WSL2 `Leaner` workers on E:
- Local Lean/Lake/kernel fallback: not used and not authorized

The later documentation head `7f9a14cdae2418289416b4c9f137426a6811ab51`
records the submission ledger but is not substituted for the exact source
commit bound into the requests.

## Immutable native requests

| Request | Worker | Exact target | Scheduler publication commit |
|---|---|---|---|
| `qf-infinitesimal-629af800-core-e01` | `leaner-e-01` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.Core:leanArts` | `a4277dc9545bcbfeaaf190491ce4a4d109cafbf9` |
| `qf-infinitesimal-629af800-t3-e02` | `leaner-e-02` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.T3:leanArts` | `35ec8205865769823506c18ab9576bde636cc199` |
| `qf-infinitesimal-629af800-r3-e03` | `leaner-e-03` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.R3:leanArts` | `3b5608ab663d24e4eee7b51308cd6e619b00daea` |
| `qf-infinitesimal-629af800-alldim-e04` | `leaner-e-04` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.AllDimensions:leanArts` | `b4870f3b35aeae9798047c071cfbb248a876c0f0` |
| `qf-infinitesimal-629af800-action-e05` | `leaner-e-05` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.ActionMeasure:leanArts` | `847ae090a89d3e0864e69b86a5fb13e46ba18900` |
| `qf-infinitesimal-629af800-cert-e06` | `leaner-e-06` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.Certificates:leanArts` | `17accc02ff495c467286e0032c29722d0f0a5f59` |
| `qf-infinitesimal-629af800-obs-e07` | `leaner-e-07` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.Observations:leanArts` | `c27b66dc3b5784de8fb860cb2ac9953775612ed1` |
| `qf-infinitesimal-629af800-mmsm-e08` | `leaner-e-08` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.MMSM:leanArts` | `5d8bf891e87be2492b67d8e6613d810f090593e9` |
| `qf-infinitesimal-629af800-aggregate-e09` | `leaner-e-09` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime:leanArts` | `deb83477d25afb996f6527b349ebeb041b53eaaf` |
| `qf-infinitesimal-629af800-root-e10` | `leaner-e-10` | `+BTierLeanTreeMirror:leanArts` | `1b3c029be92e08192570cbaae36eadfccbd2c662` |
| `qf-infinitesimal-629af800-mmsm-xcheck-e11` | `leaner-e-11` | `+BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.MMSM:leanArts` | `154079c432a8168f67d7d37885fb8c2fbe3a75ca` |
| `qf-infinitesimal-629af800-root-xcheck-e12` | `leaner-e-12` | `+BTierLeanTreeMirror:leanArts` | `5e69b4c61a60aced2a2601f54cd5161bdea9a5ab` |

Publication of each immutable request establishes `SUBMITTED` only.

## Observed runtime evidence

A single scheduler snapshot exposed the two duplicate capstone jobs as active:

- request `qf-infinitesimal-629af800-mmsm-xcheck-e11`, GitHub run
  `21004242281`: `in_progress`, no conclusion;
- request `qf-infinitesimal-629af800-root-xcheck-e12`, GitHub run
  `21004249624`: `in_progress`, no conclusion.

An exact follow-up checkout of run `21004242281` through the available GitHub
connector returned HTTP 404. The authenticated direct native-diagnostics route
is not connected in this assistant environment. Consequently, no request-bound
terminal exit status or diagnostic log was available for admission here.

This ledger does not infer a result from elapsed time, queue publication,
cache state, another worker, or another target. Every unobserved terminal state
is therefore `UNKNOWN`.

## Source-level status

The published candidate contains no `sorry`, `admit`, or declared axiom in the
new bridge modules. Static inspection covered import direction, delimiter
balance, theorem direction, receiver signatures, universes, and the explicit
separation of analytical provider assumptions. Static inspection is not Lean
elaboration and is not recorded as a native pass.

## Evidence classification

| Stage | Status |
|---|---|
| Source prepared and published | yes |
| Twelve immutable E-worker requests published | yes |
| Request-bound terminal diagnostics obtained | no |
| Scoped native work pass established | no; `UNKNOWN` |
| Final A-Tier certification established | no |
| Database admission established | no |
| Published binary established | no |

The candidate is retained unchanged. There is no local or GitHub-hosted Lean
fallback.
