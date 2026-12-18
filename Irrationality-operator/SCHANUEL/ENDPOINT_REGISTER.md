# SCHANUEL — endpoint register

Target: universal classical Schanuel.  
Status: CX / open.

| ID | Endpoint | Role | Status |
|---|---|---|---|
| SCH-00 | Universal statement for arbitrary finite Q-linearly independent complex tuples | Acceptance target | CX |
| SCH-01 | Equivalent finite-selection theorem: select n algebraically independent observations from z_i and exp(z_i) | Exact Lean-facing root | WX |
| SCH-02 | Universal reduction from arbitrary tuples to an existing proved endpoint, if one is found | Optional strategy, not an assumed lemma | WX / route unidentified |
| SUP-01 | FDSP2_HYPERTRANSCENDENCE_GERMS | Structured functional input | Existing source candidate; not native-verified |
| SUP-02 | FDSP2_CONTINUUM_DILATIONS | Structured parameter-space input | Existing source candidate; not native-verified |
| SUP-03 | PARTIAL_SCHANUEL | Restricted stronger +1 endpoint | Conditional; providers open |
| SUP-04 | PAIRWISE_PARTIAL_SCHANUEL | Restricted pairwise endpoint | PRELEAN; analytic pair proof not natively verified |
| SUP-05 | PARTIAL_PARTIAL_SCHANUEL | Restricted full paired endpoint | A-Tierable-potential; PP-B1b open |

## Dependency rules

1. SCH-01 is equivalent to SCH-00, not a weaker substitute.
2. SUP-01 through SUP-05 are optional supporting results. They are not dependencies unless a universal adapter is proved.
3. The classical lower bound is n. No +1 or 2n target is required.
4. The universal input is arbitrary. No fixed FDSP₂ code, branch index, generic point, or exceptional-set avoidance assumption may enter the root theorem.
5. A universal reduction is not established merely by matching cardinalities of parameter sets.

## Active WX accounting

- SCH-01: prove the universal finite-selection theorem.
- SCH-02: determine whether an existing endpoint admits a genuine universal adapter; if no adapter exists, retire this strategy and work directly on SCH-01.

These are two open work obligations, not two proven lemmas. They must not be relabelled BX without complete on-paper derivations.
