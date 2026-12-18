# secondgen PreLean dependency map

## Directed graph

```text
Apéry recurrence / Apéry limit
          |
          v
GP discrete moment measure -----> GP Gram (positive semidefinite)
          |                                  |
          |                                  v
          |                         graded polynomial moments
          |                                  |
          v                                  v
FDSP2 coefficient code -> boundary-jet identity -> P_ADMISSION
          |                                  ^
          v                                  |
FDSP2 functional hypertranscendence          |
          |                                  |
          v                                  |
boundary/specialization transfer (WX) --------+

FDSP1 prime-local resolvents -----------------+
KING / Royal Court rank-transfer (WX) --------+
                                              |
                                              v
                                         P_COHERENCE
                                              ^
                                              |
AHVRPNT resonance -> polarized Gram bridge (WX)
QQRH faithful-nullspace provider (CX/WX)
                                              |
                                              v
                                  UNIVERSAL_P_REALIZATION
                                              |
                                              v
                                      GLOBAL_P_CLOSURE
```

Arrows are intended dependency edges, not proved implications.

## Module proposal

```text
secondgen/
  README.md
  PreLean/
    PRELEAN_AUDIT.md
    DEPENDENCY_MAP.md
    APERY_AHVR_GRAM_PFA_B-TIER.txt
    LeanPlan.md
    main.lean                 # create only after package/import design is fixed
    Spine/
      Foundations/
      Arithmetic/
      FDSP/
      Admission/
      Coherence/
      Realization/
      Closure/
```

## Import rules

- `Foundations` contains only definitions and independently established
  imported interfaces.
- `Arithmetic` may import the GP moment and Apéry recurrence foundations.
- `FDSP` may import the exact parent FDSP2 package, but boundary transfer is
  a separate theorem and must not be hidden inside a wrapper.
- `Admission` imports the arithmetic and FDSP interfaces and defines the
  relation/evaluation objects. It must not import Coherence or Closure.
- `Coherence` imports Admission and the independent AHVRPNT / QQRH /
  rank-transfer interfaces.
- `Realization` imports Coherence and constructs forward/reverse maps.
- `Closure` imports Realization and proves the relation-kernel theorem.

No circular import is permitted. In particular, P_ADMISSION must not depend
on GLOBAL_P_CLOSURE or on the target algebraic-independence conclusion.

## Evidence labels

- AX: established theorem/identity with source and scope.
- CX: explicit conjectural input.
- WX: unresolved mathematical obligation.
- BX: complete on-paper derivation awaiting Lean verification.

A source file existing, a parent package having a historical work pass, or a
diagram being commutative by intention does not change these labels.
