# Schanuel hierarchy — canonical target separation

Branch: main
Scope: FDSP₂ family versus universal complex inputs
Status: prelean architecture; no theorem strength or evidence is promoted by naming.

## 1. Three frozen targets

### S1 — SCHANUEL (universal CX)

For every finite Q-linearly independent family z₁,…,zₙ∈ℂ:

  trdeg_Q Q(z₁,…,zₙ, exp(z₁),…,exp(zₙ)) ≥ n.

This is the classical universal Schanuel conjecture. Its domain is arbitrary finite complex tuples.

### S2 — PARTIAL_SCHANUEL (FDSP₂ finite excess-one specialization)

Retain the existing formal endpoint in Main_uncompiled.lean:

For fixed admissible FDSP₂ data, there is a countable exceptional set E in the branch domain such that, outside E:
- every finite branch-value family is Q-linearly independent; and
- for every nonempty finite I⊂ℕ there is J⊂I×{value, exponential}, |J|=|I|+1, whose selected numerical observations are algebraically independent over Q.

Equivalently, the finite numerical transcendence degree is at least |I|+1.

This is stronger than the lower bound n supplied by classical Schanuel on the same tuple, but it is restricted to this special FDSP₂ family and currently has explicit Ax and specialization providers. Do not identify it with the generic differential Ax statement without retaining its provider assumptions and transfer lemmas.

### S3 — PARTIAL_PARTIAL_SCHANUEL (FDSP₂ full paired specialization)

Proposed stronger endpoint:

For fixed admissible FDSP₂ data, there is a countable exceptional set E⊂Dρ such that for every s∈Dρ\E and every finite I⊂ℕ:

  AlgebraicIndependent_Q (fun j : I × Bool => if j.2 then exp(f_j.1(s)) else f_j.1(s)).

Equivalently:

  trdeg_Q Q(f_j(s), exp(f_j(s)) : j∈I) = 2|I|.

This is a full paired-independence assertion for one constructed family, not classical Schanuel for arbitrary complex inputs.

## 2. Correct implication graph

The valid strength implication is:

  PARTIAL_PARTIAL_SCHANUEL → PARTIAL_SCHANUEL

Reason: from 2|I| algebraically independent observations, choose any |I|+1 distinct labels in I×Bool. Their subfamily is algebraically independent. The branch values are also a subfamily, hence Q-linearly independent. The same exceptional set works.

There is also a separate implication from universal SCHANUEL:

  SCHANUEL → FDSP₂ classical-bound corollary

with trdeg_Q Q(f_j(s), exp(f_j(s)) : j∈I) ≥ |I|, provided the specialized values f_j(s) are Q-linearly independent.

Do NOT draw SCHANUEL → PARTIAL_SCHANUEL: classical Schanuel only gives |I|, whereas the current PARTIAL_SCHANUEL endpoint requires |I|+1. No general implication is known from the current assumptions.

Do NOT draw PARTIAL_SCHANUEL → SCHANUEL: the FDSP₂ theorem only treats its designated family, not arbitrary complex tuples.

PARTIAL_PARTIAL_SCHANUEL does not imply universal SCHANUEL either; it proves full independence only for the FDSP₂ family.

## 3. Existing anchor audit — critical correction

The current FDSP2_HYPERTRANSCENDENCE_GERMS theorem states algebraic independence over ℂ of:

  Sum.elim (fun j => germ (jetValue untwisted ... j)) baseGerm.

baseGerm consists of the argument coordinate and ordinary shifted L-derivative rows. It is NOT the family of exponentials of the selected zero-order branch functions.

The existing branchGerms_independent theorem extracts the selected branch-value germs from this source. It does not establish joint independence of {branchGerm k, branchExpGerm k : k∈ℕ}.

In particular, algebraic independence of the f_k as functions does not by itself imply algebraic independence of exp(f_k) jointly with the f_k. That is the decisive additional lemma for PARTIAL_PARTIAL_SCHANUEL.

The present NumericalSpecializationProvider.finite_specializes assumes algebraic independence of branchObservationGerm, whose right summand is branchExpGerm. It is a provider interface, not a proof of that germ-independence hypothesis.

## 4. Proof spine for PARTIAL_PARTIAL_SCHANUEL

PP-B1 — Paired functional independence:
Prove AlgebraicIndependent ℂ (branchObservationGerm ...) on the right half-plane, including both branch functions and their exponentials. Existing FDSP2 germ theorem only proves the branch-value subfamily. A new analytic/differential argument is required for the exponentials.

PP-B2 — Domain transfer:
Transfer paired independence from right-half-plane germs to holomorphic functions on Dρ. Prove the restriction/identity map is injective on the relevant analytic functions on the common connected domain. Do not silently identify the germ types.

PP-B3 — Countable polynomial tests:
Use the analytic polynomial-evaluation lemma, countability of MvPolynomial over a countable index type, and the countable analytic-zero exclusion theorem. The actual tests must be indexed by all rational polynomials in the paired observations.

PP-B4 — One common exceptional set:
Show the union of all zero sets is countable and contained in Dρ. Ensure every polynomial that is not identically zero is excluded.

PP-B5 — Numerical specialization:
Outside E, every nonzero rational polynomial in every finite paired subfamily is nonzero. Conclude algebraic independence over Q and exact finite trdeg 2|I|.

## 5. Relation to PARTIAL_SCHANUEL

PARTIAL_PARTIAL_SCHANUEL → PARTIAL_SCHANUEL is a purely finite-subfamily argument, once both targets use the same branch family, domain, and exceptional set.

For each nonempty finite I, choose J⊂I×Bool with |J|=|I|+1. Restrict full paired algebraic independence to J. Restricting to the value coordinates also gives Q-linear independence of the branch values.

This implication does not require Ax–Schanuel.

The converse is not justified: an |I|+1 independent subfamily among 2|I| observations need not make all 2|I| observations independent.

## 6. Status and PRELEAN decision

- SCHANUEL: CX, universal conjecture.
- PARTIAL_SCHANUEL: existing conditional FDSP₂ target; provider obligations remain explicit.
- PARTIAL_PARTIAL_SCHANUEL: A-Tierable-potential, not PRELEAN ADMISSIBLE.

The first admissibility gate for PARTIAL_PARTIAL_SCHANUEL is PP-B1. The existing germ anchor does not discharge it. Before submission, either prove the joint exponential-germ independence theorem or weaken the proposed target to a paired subfamily statement whose functional independence is actually established.

No global axioms, sorry, or admit may be introduced to conceal PP-B1. A conditional theorem may expose a named conjectural/provider parameter, but must label it explicitly.

## 7. Immediate work order

1. Preserve the existing PARTIAL_SCHANUEL source and its frozen theorem unchanged.
2. Create a separate PARTIAL_PARTIAL_SCHANUEL directory and theorem namespace.
3. Define the full paired numerical target and the finite restriction lemma.
4. Isolate PP-B1 as the sole new mathematical dependency.
5. Reuse the countable-zero machinery only after PP-B1 is proved.
6. Mark PRELEAN ADMISSIBLE only when the paired germ-independence derivation and exact pinned APIs are complete.

## 8. Universal-goal orientation (2026-12-18)

The research root is now explicitly oriented toward S1, the universal classical Schanuel conjecture. The restricted endpoints S2 (PARTIAL_SCHANUEL) and S3 (PARTIAL_PARTIAL_SCHANUEL) remain subordinate programs and retain their original definitions.

The new [SCHANUEL_GOAL_SPINE.md](SCHANUEL_GOAL_SPINE.md) records the universalization bridge U. The current generic FDSP₂ specialization theorem only applies outside a countable exceptional set for a designated analytic family; it does not establish the lower bound for an arbitrary prescribed tuple. Exact realization with prescribed-point coverage or an independent universal argument is required.

This is a change in research orientation and dependency presentation, not an evidence promotion or a claim that the universal conjecture follows from either restricted endpoint.
