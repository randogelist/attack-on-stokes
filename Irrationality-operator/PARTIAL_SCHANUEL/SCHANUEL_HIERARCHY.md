# Schanuel hierarchy — endpoint-calibrated register

Branch: main  
Scope: universal classical Schanuel and existing FDSP₂ subprograms  
Status: conjectural root; restricted endpoints retain their exact scopes

## S0 — SCHANUEL (universal CX)

For every finite Q-linearly independent z₁,…,zₙ∈C:

  trdeg_Q Q(z₁,…,zₙ, exp(z₁),…,exp(zₙ)) ≥ n.

This is the top-level research goal.

## S1 — FDSP2_HYPERTRANSCENDENCE_GERMS / CONTINUUM_DILATIONS

The germ theorem gives algebraic independence over C of the indexed FDSP₂ jet/ordinary-derivative germ family. The selected branch-value germs are a subfamily. The continuum-dilations endpoint gives continuum many independent dilation-indexed elements over the coefficient field.

Neither theorem asserts numerical independence at arbitrary prescribed points or represents every finite Q-independent complex tuple. Repository evidence currently classifies the FDSP₂ Lean source as an unsubmitted candidate.

## S2 — value-only numerical specialization

Using the selected branch-value germ family, common-domain analyticity, nonzero rational polynomial tests and countable isolated-zero sets, one obtains a countable exceptional set outside which the numerical sequence z_k is algebraically independent over Q.

This yields rational linear independence and, with countable generation, exact aleph₀ transcendence degree of the generated observation field. It does not prove independence involving exponentials.

## S3 — PAIRWISE_PARTIAL_SCHANUEL

For each k, nonconstant analytic f_k gives algebraic independence of f_k and exp(f_k) over C. The on-paper proof uses open mapping and exponential-polynomial independence. Countably many rational polynomial tests give a common exceptional set for all k.

Status: on-paper derivation, with the exponential-polynomial differential-operator lemma and Lean/native verification outstanding. Pairwise independence is not joint independence across indices.

## S4 — PARTIAL_SCHANUEL

The frozen conditional FDSP₂ theorem requires a countable exceptional set such that:
- every finite branch-value tuple is Q-linearly independent;
- for every nonempty finite I, some |I|+1 observations among the values and exponentials are algebraically independent over Q.

The finite +1 clause is supplied conditionally by AxFiniteObservationProvider; numerical specialization is supplied conditionally by NumericalSpecializationProvider. The conditional assembly's historical native work pass does not discharge these providers.

## S5 — PARTIAL_PARTIAL_SCHANUEL

For every finite I, all 2|I| paired observations {z_k, exp(z_k)} are jointly algebraically independent over Q outside one common countable exceptional set.

This implies S4 and S3. It does not follow from S3 or S4.

The existing FDSP₂ anchor gives independence of the values, not their exponentials jointly. PP-B1a (each individual pair) has an on-paper proof route; PP-B1b (full joint family) remains OPEN. One-derivation Ax rank one does not supply the required 2|I| rank.

## 6. Implication graph

- S5 ⇒ S4.
- S5 ⇒ S3.
- S4 ⇏ S5 on current information.
- S3 ⇏ S5.
- S0 ⇒ the classical ≥|I| lower bound for every FDSP₂ finite tuple whose values are Q-linearly independent.
- S0 does not by itself imply the stronger +1 clause S4.
- No S1–S5 restricted endpoint currently implies S0.

## 7. Universal bridge U

The universal goal requires the classical lower bound for arbitrary finite Q-linearly independent complex tuples. No existing endpoint in this register establishes a map or invariant that transports the restricted FDSP₂ statements to arbitrary tuples.

The continuum cardinality of the dilation family is not a surjectivity theorem. The generic countable-exceptional-set specialization is not a theorem about every prescribed point.

U is therefore an OPEN new theorem obligation. Its route must be derived from an actual existing endpoint or a separate universal argument; exact realization is not assumed.

## 8. Work order and evidence

1. Complete value-only specialization and its aleph₀ capstone.
2. Complete PAIRWISE_PARTIAL_SCHANUEL.
3. Discharge the Ax and specialization providers for PARTIAL_SCHANUEL.
4. Investigate PP-B1b for full paired independence.
5. Audit FDSP2_CONTINUUM_DILATIONS and all actual parameter maps for a genuine universal bridge.
6. Only after U is proved may the universal SCHANUEL root be assembled.

No theorem strength or evidence is promoted by this register. No global axiom, sorry, or admit may conceal an open endpoint.
