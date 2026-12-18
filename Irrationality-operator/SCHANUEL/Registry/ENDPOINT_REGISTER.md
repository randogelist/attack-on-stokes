# SCHANUEL — endpoint register

Target: universal classical Schanuel.
Status: CX / open.

| ID | Endpoint | Role | Status |
|---|---|---|---|
| SCH-00 | Universal statement for arbitrary finite Q-linearly independent complex tuples | Acceptance target | CX |
| SCH-B0 | Finite-generation equivalence between field transcendence degree and a maximal algebraically independent subfamily | Bridge to finite selection | BX; Lean verification pending |
| SCH-01 | Universal finite-selection theorem: for every arbitrary Q-linearly independent tuple, select n algebraically independent observations from z_i and exp(z_i) | Exact Lean-facing root | WX |
| SUP-01 | FDSP2_HYPERTRANSCENDENCE_GERMS | Structured functional input | Existing source candidate; not native-verified |
| SUP-02 | FDSP2_CONTINUUM_DILATIONS | Structured parameter-space input | Existing source candidate; not native-verified |
| SUP-03 | PARTIAL_SCHANUEL | Restricted stronger +1 endpoint | Conditional; providers open |
| SUP-04 | PAIRWISE_PARTIAL_SCHANUEL | Restricted pairwise endpoint | PRELEAN; analytic pair proof not natively verified |
| SUP-05 | PARTIAL_PARTIAL_SCHANUEL | Restricted full paired endpoint | A-Tierable-potential; PP-B1b open |
| SUP-06 | FDSP2_CLASSICAL_SCHANUEL_MATCH | Exact classical lower bound for FDSP2-generated finite tuples | Supporting PRELEAN candidate; does not cover arbitrary inputs |

## Dependency rules

1. SCH-B0 proves the equivalence between the transcendence-degree conclusion and the finite-selection conclusion. SCH-01 is therefore equivalent to SCH-00, not a weaker substitute.
2. SUP-01 through SUP-06 are optional supporting results. They are not dependencies unless a universal adapter is proved.
3. The classical lower bound is n. No +1 or 2n target is required.
4. The universal input is arbitrary. No fixed FDSP2 code, branch index, generic point, or exceptional-set avoidance assumption may enter the root theorem.
5. A universal reduction is not established merely by matching cardinalities of parameter sets.

## Optional strategy question

Audit whether any existing endpoint or parameter map supplies a genuine universal adapter. This is exploratory work, not a separate theorem requirement. If no adapter is established, pursue SCH-01 directly.

## Active WX accounting

- SCH-01: prove the finite-selection statement for every arbitrary Q-linearly independent finite tuple in C.

SCH-B0 is B-Tier closed by [SCH-B0_FINITE_SELECTION.md](../Bridges/SCH-B0_FINITE_SELECTION.md); its Lean proof remains pending. SCH-00 remains CX. SCH-01 remains WX until a complete on-paper derivation of the universal theorem exists. No supporting endpoint is promoted by this register.
