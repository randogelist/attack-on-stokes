# SCHANUEL — classical universal target

Status: CX / open conjecture.  
Scope: arbitrary finite complex tuples, not only FDSP₂ specializations.

## Frozen goal

For every n ≥ 1 and every tuple z₁,…,zₙ ∈ ℂ linearly independent over ℚ,

`trdeg_ℚ ℚ(z₁,…,zₙ, exp(z₁),…,exp(zₙ)) ≥ n`.

This is the sole acceptance criterion. No stronger inequality or
independence conclusion is required.

## Canonical proof interface

- [Statement.lean](Statement.lean): exact universal proposition and
  finite-selection formulation; definitions only.
- [Spine/PROOF_SPINE.md](Spine/PROOF_SPINE.md): arbitrary-input proof spine.
- [Spine/FDSP2_TO_SCHANUEL_DEPENDENCY.md](Spine/FDSP2_TO_SCHANUEL_DEPENDENCY.md):
  parent-to-target dependency audit.
- [Spine/PROPOSAL_RATIONAL_RANK_FILTRATION.md](Spine/PROPOSAL_RATIONAL_RANK_FILTRATION.md):
  exploratory spine separating algebraic, nonalgebraic, and mixed input directions.
- [Adapters/FDSP2/README.md](Adapters/FDSP2/README.md): FDSP₂ route and
  missing arbitrary-tuple adapter.
- [Bridges/SCH-B0_FINITE_SELECTION.md](Bridges/SCH-B0_FINITE_SELECTION.md):
  finite-generation equivalence (BX on paper; Lean verification pending).
- [Registry/ENDPOINT_REGISTER.md](Registry/ENDPOINT_REGISTER.md):
  endpoint classifications.
- [Registry/SOURCE_MAP.md](Registry/SOURCE_MAP.md): supporting-source
  inventory.
- [Registry/SCHANUEL_B-TIER.txt](Registry/SCHANUEL_B-TIER.txt): active
  B-Tier state.

## Native_schanuel research

[Native_schanuel_Four_Assertions.md](Native_schanuel_Four_Assertions.md) derives
a common trace criterion for four arithmetic assertions at length two.
It also gives a finite Gram matrix test and a Mangoldt residue formula.
The estimate needed at π remains open. This research note leaves the
universal target and its evidence status unchanged.

## FDSP₂ support chain

```
FDSP2_HYPERTRANSCENDENCE_GERMS
        ↓
FDSP2 analytic evaluation and generic specialization
        ↓
FDSP2_CLASSICAL_SCHANUEL_MATCH
(restricted FDSP₂ tuples; lower bound n)
        ↓
arbitrary-tuple adapter                                  OPEN
        ↓
CLASSICAL_SCHANUEL
```

The FDSP₂ parent and restricted classical-match endpoint have no Ax, RH,
or other conjectural premise in their theorem statements. Their source and
verification status remain separate: the FDSP₂ package describes itself as
an unsubmitted source candidate, and the classical-match PRELEAN audit
records native elaboration obligations. “Unconditional” means
conjecture-free theorem statement, not kernel-verified proof.

The missing adapter must handle every prescribed Q-linearly independent
tuple. Generic specialization outside a countable exceptional set,
continuum cardinality, or existence of some good FDSP₂ tuple does not
discharge that universal quantifier.

## Deliberately excluded

Classical Schanuel does not require:

- transcendence degree ≥ n+1;
- algebraic independence of all 2n observations;
- pairwise independence of every value/exponential pair;
- an infinite-family aleph-zero capstone;
- an FDSP₂ representation of the arbitrary input;
- Ax's differential Schanuel theorem as a formal premise.

Historical packages remain optional research sources, not mandatory
dependencies.

## Evidence boundary

The universal target remains CX and SCH-01 remains WX. SCH-B0 is BX on
paper with Lean verification pending. No universal proof, Lean compilation,
native worker pass, bridge closure, or final certification is claimed.
