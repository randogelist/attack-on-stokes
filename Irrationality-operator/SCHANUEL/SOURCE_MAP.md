# SCHANUEL — repository source map

Canonical target: [README.md](README.md).  
Canonical proof spine: [PROOF_SPINE.md](PROOF_SPINE.md).  
B-Tier register: [SCHANUEL_B-TIER.txt](SCHANUEL_B-TIER.txt).

## Universal target

The Lean-facing root is [Statement.lean](Statement.lean). It defines the exact transcendence-degree statement and the finite-selection proposition without introducing either as an axiom. The on-paper equivalence between them is recorded in [FINITE_SELECTION_BRIDGE.md](FINITE_SELECTION_BRIDGE.md) (SCH-B0, BX; Lean proof pending).

The theorem input is an arbitrary finite tuple in C that is linearly
independent over Q. Its conclusion is only the classical lower bound n.
The Lean-facing equivalent is to select n algebraically independent members
from the 2n values and exponentials.

## Supporting source inventory

| Source | Existing content | Relevance | Boundary |
|---|---|---|---|
| Statement.lean | CLASSICAL_SCHANUEL and CLASSICAL_SCHANUEL_FINITE_SELECTION | Exact universal Lean statement interface | Definitions only; no proof or axiom |\n| FINITE_SELECTION_BRIDGE.md | SCH-B0 | Finite-generation equivalence | BX on paper; Lean verification pending |\n| ../FDSP2_HYPERTRANSCENDENCE/main.lean | FDSP2_HYPERTRANSCENDENCE_GERMS, FDSP2_CONTINUUM_DILATIONS | Structured functional independence | Not arbitrary numerical tuples; no surjectivity claim |\n| ../FDSP2_CLASSICAL_SCHANUEL_MATCH/Main.lean | FDSP2_CLASSICAL_SCHANUEL_MATCH | Restricted exact-strength Schanuel bound for branch-selected tuples | Supporting family result only; does not cover arbitrary tuples |\n| ../FDSP2_ANALYTIC_FOUNDATION/ | Shared analytic specialization support | Polynomial nontriviality and generic specialization | Supporting infrastructure; no universal input adapter |
| ../FDSP2_CLASSICAL_SCHANUEL_MATCH/Main.lean | FDSP2_CLASSICAL_SCHANUEL_MATCH | Restricted exact-strength lower bound for branch-selected tuples | Supporting endpoint only; not arbitrary inputs |\n| ../PARTIAL_SCHANUEL/Core_uncompiled.lean | Branch shifts and selected value-germ family | Structured input family | Family-specific |
| ../PARTIAL_SCHANUEL/AxBridge_uncompiled.lean | AxFiniteObservationProvider | Restricted finite +1 route | Explicit provider remains undischarged |
| ../PARTIAL_SCHANUEL/Specialization_uncompiled.lean | NumericalSpecializationProvider | Generic numerical specialization | Generic exceptional-set result, not arbitrary prescribed points |
| ../PARTIAL_SCHANUEL/Main_uncompiled.lean | Conditional PARTIAL_SCHANUEL assembly | Existing restricted endpoint | Historical native build checks interfaces, not providers |
| ../PARTIAL_PARTIAL_SCHANUEL/PairwiseSpecialization.lean | Conditional countable pair-test specialization | Pairwise supporting route | Requires pairwise analytic nontriviality |
| ../PARTIAL_PARTIAL_SCHANUEL/PairExponential.lean | Open-mapping scaffold for analytic pair independence | Pairwise supporting route | Not a completed independence proof |
| ../PARTIAL_PARTIAL_SCHANUEL/ExpPolynomialAlgebra.lean | Exponential-polynomial derivative core | Pairwise analytic proof support | Finite-support independence remains open |
| ../PARTIAL_PARTIAL_SCHANUEL/Statement_uncompiled.lean | Conditional full paired endpoint | Stronger restricted result | Joint PP-B1b remains open |

## Exact current inference

The FDSP₂ germ theorem gives algebraic independence of a structured analytic
family. It does not automatically imply a numerical theorem for arbitrary
complex constants. A generic specialization theorem applies outside its
exceptional set, not at every prescribed point. Continuum cardinality of a
parameter family does not prove that its evaluation map is onto C.

Pairwise independence is not joint independence. The one-derivation Ax
inequality is a restricted differential-field result; its stronger +1
conclusion is not needed for the classical target.

## Lean statement interface\n\n`Statement.lean` defines the universal root `CLASSICAL_SCHANUEL` and its finite-selection formulation. The finite-generation equivalence is the elementary bridge recorded in the B-Tier file; neither definition is a proof.\n\n## Active universal obligation

SCH-01 in the B-Tier register is the sole active WX: prove the finite
selection statement for every arbitrary Q-linearly independent finite tuple.
Use an existing source only if a concrete theorem adapter with matching
hypotheses is actually proved.

No compilation, worker submission, bridge closure, or evidence promotion is
claimed by this source map.
