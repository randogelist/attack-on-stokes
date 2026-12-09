# Cycle 01 — isolated downward specialization work

Branch: main. Target: B-Tier conditional assembly. Worker: leaner-e-01.
No provider-pin or project-goal change. No local Lean/Lake/kernel execution.

## Source and immutable submission register

| Folder / target | Source revision | Scheduler publication | Request |
|---|---|---|---|
| Endpoint statement aggregate | b3a53cc8380f4c5acc721a9233ca11ad393e4542 | 459b4f89c3799f2182da4a9e91e43e66c79627ef | the-end-of-rh-endpoints-b3a53cc8-e01-r1 |
| DirichletGRH.FromUniversal | ba5868cdf4ac089501b984646eaa0e0a4a111247 | 47b72e420801171a85e1bdebcb4c26e0bdd4d11d | the-end-of-rh-dirichlet-ba5868c-e01-r1 |
| DedekindRH.LiteralCoverage | 2d6d8567d0a61a9597fbba54176778e6544fb4fd | dd70b4b7ff439a69d4403a1bca5dd7921eda475f | the-end-of-rh-dedekind-2d6d856-e01-r1 |
| RiemannHypothesis.FromDirichlet | 362ad91cd438d624fcd1bfa7fdb3819b7e2ab3ce | fe72101dbb34d6f596238808c8a4dd5c52f28db3 | the-end-of-rh-riemann-362ad91-e01-r1 |

All requests use package The_end_of_rh, native worker 01, exact named module
leanArts targets, and immutable request files. Each publication was read back.
The first two requests were inspected once by exact scheduler commit after
independent folder work; no matching run records were returned. No compiler
state is inferred. The remaining requests have publication evidence only.
All four are SUBMITTED with native terminal result UNKNOWN. Do not retry
or infer a work pass in the absence of matching diagnostics.

## New indexed nodes (source candidates only)

- AX06-DIR01: literalDirichletFamily: actual primitive-character zero family.
- AX06-DIR02: DIRICHLET_GRH_OF_UNIVERSAL_COVER: exact downward restriction.
- AX06-DIR03: withLiteralDirichlet, literalDirichlet_cover:
  construct coverage before fixing the Master hypothesis.
- AX06-DED01: DedekindContinuation.eqOn_punctured: analytic uniqueness
  away from the pole, by the identity theorem.
- AX06-DED02: DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION: one continuation
  suffices for the universally quantified fieldwise endpoint.
- AX06-DED03: LiteralDedekindValue, literalDedekindFamily:
  small carrier of actual functions, with genuine continuation provenance.
- WA01-DED04: ALL_FIELD_DEDEKIND_OF_LITERAL: exact all-field descent with
  the remaining independent existence premise AllDedekindContinuationsExist.
- AX06-DED05: withLiteralDedekind, literalDedekind_cover:
  construct the literal family extension before assuming Master.
- AX14-RH01: classical RH statement isolated from an unrelated namespace.
- AX14-RH02: DIRICHLET_TO_RIEMANN: historical strip argument moved into
  Endpoints/RiemannHypothesis/FromDirichlet.lean; old import facade preserved.
- AX14-RH03: CLASSICAL_RH_OF_UNIVERSAL_DIRICHLET_COVER and
  CLASSICAL_RH_OF_FIXED_EXTENDED_UNIVERSAL: direct literal RH route.

The new literal Dedekind carrier identifies equal analytic functions, not
number-field labels. The actual fieldwise theorem quantifies over each
number field, and is not vacuous when no continuation exists.

The direct alternative branch avoids cyclotomic factorization for the
Dirichlet and classical RH endpoints only. The original full capstone
retains its provider packet; no unverified direct branch has been substituted.
Full Grand/Hecke/Artin/motivic realization and classical arithmetic provider
construction remain open. No extension of Master from an old U to a new U
has been proved or assumed.

All new sources are uncompiled candidates pending the exact native results.
