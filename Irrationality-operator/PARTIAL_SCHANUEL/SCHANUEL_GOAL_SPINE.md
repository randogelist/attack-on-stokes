# SCHANUEL — endpoint-calibrated goal spine

Branch: main  
Research goal: classical universal Schanuel conjecture  
Status: CX / open  
Subprograms: FDSP₂ hypertranscendence, PARTIAL_SCHANUEL, PAIRWISE_PARTIAL_SCHANUEL, PARTIAL_PARTIAL_SCHANUEL

## 1. Universal endpoint

For every finite tuple z₁,…,zₙ in C that is linearly independent over Q,

  trdeg_Q Q(z₁,…,zₙ, exp(z₁),…,exp(zₙ)) ≥ n.

This is the universal SCHANUEL target. None of the current FDSP₂ endpoints has this quantifier.

## 2. Existing endpoint inventory — preserve exact scopes

### E1 — FDSP2_HYPERTRANSCENDENCE_GERMS

For fixed admissible FDSP₂ code, the source declaration gives algebraic independence over C of the indexed family consisting of the jet-value germs together with the argument coordinate and ordinary shifted L-derivative rows.

The selected zero-order branch functions f_k are a subfamily. Hence their right-half-plane germs are algebraically independent over C.

The source also contains FDSP2_CONTINUUM_DILATIONS: a continuum-indexed dilation family is algebraically independent over the generated coefficient field.

Scope boundary:
- these are functional/germ or coefficient-field independence statements;
- they are not numerical specialization theorems at arbitrary prescribed points;
- continuum many parameters do not by themselves imply that every finite Q-linearly independent tuple of complex constants is represented.

Repository evidence note: FDSP2 README classifies the Lean source as an unsubmitted candidate. Downstream use does not upgrade that evidence.

### E2 — PARTIAL_SCHANUEL

For fixed admissible FDSP₂ data, the frozen conditional theorem asks for one countable exceptional set E⊂Dρ such that outside E:
1. every finite branch-value tuple is Q-linearly independent;
2. for each nonempty finite I, some J⊂I×{value, exponential}, |J|=|I|+1, gives algebraically independent specialized observations over Q.

Thus the mixed finite transcendence degree is at least |I|+1. Its source interface is explicitly conditional on:
- AxFiniteObservationProvider;
- NumericalSpecializationProvider.

The existing conditional source assembly has a historical native work pass, but that only checks the provider interfaces and assembly. It does not discharge either provider.

### E3 — PAIRWISE_PARTIAL_SCHANUEL

A separate weaker endpoint asks for one countable exceptional set such that, for every branch index k, the pair (z_k, exp(z_k)) is algebraically independent over Q.

The on-paper analytic lemma is available: if f is nonconstant holomorphic on a connected open complex domain, then f and exp(f) are algebraically independent over C. The proof uses the open mapping theorem and linear independence of polynomial-exponential terms.

For each FDSP₂ branch, nonconstancy follows from singleton branch-germ independence. A common countable exceptional set is then obtained by indexing all nonzero rational two-variable polynomial tests over k.

Status: on-paper derivation / PRELEAN work only. The exponential-polynomial differential-operator lemma and Lean integration remain open. Pairwise independence does not imply joint independence across distinct k.

### E4 — PARTIAL_PARTIAL_SCHANUEL

For every finite I, the full paired family {z_k, exp(z_k) : k∈I} is algebraically independent over Q, giving exact transcendence degree 2|I|, outside one common countable exceptional set.

This is stronger than PARTIAL_SCHANUEL and implies it by finite-subfamily selection.

Critical open endpoint: PP-B1b, joint functional algebraic independence of all branch values and exponentials. FDSP2_HYPERTRANSCENDENCE_GERMS supplies the values, not the exponentials jointly. The one-derivation Ax theorem does not automatically supply 2|I| independence.

### E5 — Ax-free value specialization (subordinate lemma, not a separate Schanuel endpoint)

The branch-value germ family is algebraically independent over C. On the common connected domain Dρ, every nonzero rational polynomial test is a nonzero analytic function. Its zero set is discrete/countable. The countable union over all finite supports and rational polynomials gives one countable E_V.

Outside E_V, the numerical value sequence (z_k) is algebraically independent over Q. This implies Q-linear independence and gives the aleph₀ lower bound for the generated observation field. Countable generation gives the upper bound.

This route is independent of Ax, but it does not establish joint value/exponential independence or the finite |I|+1 mixed bound.

## 3. Exact implication graph

- PARTIAL_PARTIAL_SCHANUEL ⇒ PARTIAL_SCHANUEL.
- PARTIAL_PARTIAL_SCHANUEL ⇒ PAIRWISE_PARTIAL_SCHANUEL.
- PAIRWISE_PARTIAL_SCHANUEL does not imply PARTIAL_PARTIAL_SCHANUEL.
- PARTIAL_SCHANUEL does not imply PARTIAL_PARTIAL_SCHANUEL.
- Universal SCHANUEL ⇒ the ordinary ≥|I| bound on any FDSP₂ finite tuple whose branch values are Q-linearly independent.
- Universal SCHANUEL does not, by itself, imply the stronger FDSP₂ +1 endpoint.
- None of E1–E5 implies universal SCHANUEL on the present evidence.

The one-derivation Ax theorem is a differential-field input for E2. It is not identical to classical Schanuel: the latter concerns arbitrary complex constants, whose derivative is zero in the ordinary function-field derivation.

## 4. Recalibrated route toward universal SCHANUEL

Do not invent an exact-realization theorem as the default next step. First identify what the existing endpoints can genuinely contribute.

### Route A — finish the established restricted results

A1. Complete Ax-free value specialization and the exact aleph₀ capstone.
A2. Complete PAIRWISE_PARTIAL_SCHANUEL using the on-paper pair lemma and countable polynomial tests.
A3. Discharge PARTIAL_SCHANUEL's actual Ax and numerical providers for the restricted +1 finite bound.
A4. Investigate PP-B1b only with a new FDSP₂-specific joint-independence argument.

These close or strengthen known restricted endpoints. They do not close universal SCHANUEL.

### Route B — universal bridge, still unidentified

The universal target requires a proof for an arbitrary finite Q-linearly independent tuple in C. The current endpoints provide no theorem that transports their restricted family statements to arbitrary tuples.

The next task is therefore not to assume exact realization, but to inspect the existing endpoint maps and determine whether any already gives:
- a surjective or sufficiently rich realization of arbitrary finite complex tuples;
- an algebraic/differential invariant that reduces arbitrary tuples to the existing FDSP₂ family;
- or a direct universal lower-bound theorem.

No such endpoint is currently identified in this repository audit. If none exists, the missing universal bridge is a new major theorem, not a routine consequence of generic specialization.

The countable exceptional-set theorem only gives a generic-point statement. It cannot be applied to an arbitrary prescribed point without an additional avoidance or realization theorem.

## 5. What the continuum endpoint does and does not provide

FDSP2_CONTINUUM_DILATIONS gives continuum many independent dilation-indexed elements over the coefficient field. It is relevant structural capacity and should remain visible in the dependency map.

It does not state that the map from dilation parameters to numerical specializations is onto C, nor that arbitrary finite Q-independent tuples can be encoded while preserving exponentials and the required transcendence degree. Do not infer either property from cardinality alone.

## 6. Work order

1. Finish E5 (value-only specialization and exact countable transcendence degree) as a clean Ax-free component.
2. Finish E3 (pairwise value/exponential independence), keeping its weaker scope explicit.
3. Continue E2 (restricted +1 finite mixed rank) through the authenticated one-derivation Ax application and common specialization provider.
4. Investigate E4 (full paired independence) separately; PP-B1b is genuinely open.
5. Audit FDSP2_CONTINUUM_DILATIONS and the other existing parameterization/realization endpoints for a genuine universal bridge. Do not posit surjectivity or exact realization without proof.
6. Only then formulate a new universal bridge U with exact source and target. The final universal theorem remains CX until U and the classical lower bound are established.

## 7. Evidence discipline

- SCHANUEL: CX, universal and open.
- FDSP2_HYPERTRANSCENDENCE_GERMS / CONTINUUM_DILATIONS: source theorem candidates; repository README says not natively submitted.
- PARTIAL_SCHANUEL: conditional source assembly; providers remain undischarged.
- PAIRWISE_PARTIAL_SCHANUEL: on-paper analytic pair result; Lean proof and native verification outstanding.
- PARTIAL_PARTIAL_SCHANUEL: A-Tierable-potential; PP-B1b open.
- E5: revised PRELEAN route; no native verification from this update.
- Universal bridge U: not yet identified from existing endpoints.

No source result is promoted by this document. No worker request, compilation, closure signal, conditional-formal-closure, certification, or A-Tier transition is claimed.
