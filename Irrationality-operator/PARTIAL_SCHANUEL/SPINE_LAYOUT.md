# SCHANUEL-oriented rearranged spine

Branch: main  
Research goal: universal SCHANUEL  
Active implementation target: PARTIAL_SCHANUEL  
Mode: source architecture / PRELEAN  
Evidence status: no promotion

## Goal boundary

The research direction is classical universal Schanuel:

  for every finite Q-linearly independent tuple z₁,…,zₙ in C,
  trdeg_Q Q(z₁,…,zₙ, exp(z₁),…,exp(zₙ)) >= n.

The existing PARTIAL_SCHANUEL target remains a restricted FDSP₂-family theorem. This file rearranges its dependencies as a subordinate route toward the universal goal; it does not rename the restricted endpoint or claim that it implies universal Schanuel.

The canonical goal-oriented hierarchy, including the universalization gap, is [SCHANUEL_GOAL_SPINE.md](SCHANUEL_GOAL_SPINE.md). The target-separation audit remains in [SCHANUEL_HIERARCHY.md](SCHANUEL_HIERARCHY.md).

## Lane V — Ax-free value-family independence

FDSP₂ `family_independent`
→ `branchGerms_independent`
→ common-domain analyticity and rightHalf/codiscrete germ transfer
→ nonzero rational polynomial tests
→ discrete/countable zero sets
→ one countable exceptional set E_V
→ numerical algebraic independence of all z_k over Q outside E_V.

This proves value-family independence for generic points of the designated FDSP₂ analytic family. It does not prove joint independence of z_k and exp(z_k), and does not cover arbitrary complex tuples.

## Lane C — exact infinite transcendence degree

Lane V
→ countably infinite algebraically independent value family in
  L = IntermediateField.adjoin Q (Set.range (z_k, exp(z_k)))
→ aleph0 lower bound for trdeg_Q L.

Countable generation of L
→ aleph0 upper bound.

Together:
  trdeg_Q L = aleph0.

This capstone is independent of Ax and Lane M.

## Lane M — restricted finite mixed Schanuel bound

FDSP₂ value independence modulo constants
→ actual meromorphic differential field and constant field C
→ exponential differential identity
→ exact authenticated one-derivation Ax theorem
→ finite |I|+1 functional mixed rank
→ finite independent mixed subfamily
→ countable simultaneous numerical specialization.

This lane supplies only the restricted FDSP₂ finite mixed-rank clause. It is not the universal Schanuel theorem. Keep the explicit Ax theorem dependency and all actual-field hypotheses visible.

## Lane PP — optional stronger restricted endpoint

Prove joint functional algebraic independence of both branch values and their exponentials, then transfer and specialize all paired rational polynomial tests. The existing FDSP₂ anchor proves only value-family independence; PP-B1 remains the critical open theorem. Full paired independence implies the restricted PARTIAL_SCHANUEL result, but not universal Schanuel.

## Lane U — universalization (critical open bridge)

For an arbitrary Q-linearly independent tuple a₁,…,aₙ∈C, prove the lower bound for exactly a_i and exp(a_i).

Potential route U1: exact realization of every tuple as an admissible FDSP₂ specialization, with proof that the prescribed point is covered by the exceptional-set theorem.

Potential route U2: a direct universal argument independent of exact FDSP₂ realization.

The current generic specialization theorem only works outside a countable exceptional set. It does not imply that an arbitrary prescribed realization point lies outside that set. No such avoidance theorem is known in the current source. This is not a technical detail: it is the quantifier gap between a generic family theorem and universal Schanuel.

## Root assembly

- Restricted family result: Lane V + Lane M.
- Restricted infinite-field result: Lane V + Lane C.
- Stronger restricted paired result: Lane PP, if PP-B1 is proved.
- Universal SCHANUEL: requires Lane U in addition to any useful restricted lanes.

## Work order

1. Complete V1–V5 and C1–C4 in the revised PS-B2.2 / PS-B3 files.
2. Keep Lane M and its Ax dependency separate.
3. Audit PP-B1 independently; do not infer exponential independence from value independence.
4. Make U the explicit top-level research question. Test exact tuple realization and the prescribed-point exceptional-set obstruction before proposing any formal bridge.
5. No universal endpoint assembly until U is proved.

## Evidence

This is an architectural rearrangement only. No Lean compilation, worker submission, bridge closure, conditional-formal-closure, final certification, or A-Tier promotion is claimed.
