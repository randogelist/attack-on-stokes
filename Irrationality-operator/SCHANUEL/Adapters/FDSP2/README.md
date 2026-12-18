# FDSP2 → classical Schanuel adapter

Status: research bridge; open. This directory is the only place where the FDSP₂
supporting program is allowed to meet the universal Schanuel proof spine.

## Terminal target

For every finite tuple z : Fin n → ℂ with LinearIndependent ℚ z,

`n ≤ Algebra.trdeg ℚ (Q(z_i, exp(z_i) : i < n))`.

No stronger conclusion is required.

## Parent endpoints

The candidate parent is
`FDSP2_HYPERTRANSCENDENCE_GERMS` in
`../../../../FDSP2_HYPERTRANSCENDENCE/main.lean`. Its source states algebraic
independence over ℂ of a structured indexed family of FDSP₂ germs, including
the deformation jets, the coordinate, and ordinary shifted Dirichlet
L-derivative rows.

The downstream restricted endpoint is
`FDSP2_CLASSICAL_SCHANUEL_MATCH` in
`../../../../FDSP2_CLASSICAL_SCHANUEL_MATCH/Main.lean`. Its source derives
the exact lower bound n for finite tuples selected from one FDSP₂ branch
family, outside one countable exceptional set.

These are unconditional in their mathematical theorem statements in the
sense that they have no Ax, RH, Schanuel, or other conjectural premise.
That does **not** mean their current source has been natively verified:
the FDSP₂ parent and the restricted consumer are source candidates whose
worker/kernel evidence must be checked independently.

## Adapter obligations

The restricted endpoint has the shape

`∃ E, E.Countable ∧ ∀ s₀ ∉ E, ∀ finite injective k,
  n ≤ trdeg_ℚ ℚ(z_k(s₀), exp(z_k(s₀)))`.

Classical Schanuel instead quantifies over every prescribed
`z : Fin n → ℂ` with `LinearIndependent ℚ z`.

The missing adapter must therefore provide, for every such prescribed tuple,
a construction and a proved transfer that places its observations inside a
valid FDSP₂ specialization covered by the parent theorem, or else derive the
finite-selection conclusion by a different universal argument.

The following do not discharge this obligation:

- cardinality of the FDSP₂ parameter or dilation set;
- generic specialization outside a countable exceptional set;
- algebraic independence of the full germ family without a numerical
  evaluation theorem at the prescribed tuple;
- the restricted FDSP₂ classical-match theorem;
- pairwise independence or independence of a countable FDSP₂-generated
  sequence.

No surjectivity, exact realization, or universal interpolation theorem is
currently asserted here.

## Minimal dependency spine

1. **FDSP2-PARENT:** establish the exact germ-independence theorem from the
   FDSP₂ construction.
2. **FDSP2-EVALUATION:** retain the analytic domain, polynomial nontriviality,
   and countable exceptional-set specialization argument.
3. **FDSP2-RESTRICTED:** derive the finite classical lower bound n for branch
   tuples (the existing `FDSP2_CLASSICAL_SCHANUEL_MATCH` source).
4. **SCH-ADAPTER:** prove a universal map from arbitrary Q-linearly
   independent complex tuples to the restricted endpoint, with exact
   hypotheses and no omitted exceptional-point condition.
5. **SCH-01:** prove the universal finite-selection theorem in
   `../Statement.lean`.

Steps 1–3 are supporting source work, not a proof of steps 4–5. Step 4 is the
central open research obligation.

## Evidence labels

- Mathematical status: source-level candidate.
- Conjectural assumptions: none in the stated FDSP₂ theorem interfaces.
- Lean verification: not inferred from source presence.
- Native E-worker result: not inferred from prior package references.
- Universal Schanuel: open; no proof claim.
