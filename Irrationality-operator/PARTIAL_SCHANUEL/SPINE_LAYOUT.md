# PARTIAL_SCHANUEL — optional restricted dependency layout

This file is retained for the FDSP₂-specific +1 theorem only. It is not the
canonical proof spine for universal classical SCHANUEL.

Canonical universal target: [../SCHANUEL/README.md](../SCHANUEL/README.md).

The lanes below remain optional supporting work:
- Lane V: value-only generic specialization for the designated FDSP₂ family.
- Lane C: exact aleph-zero transcendence degree of its countably generated observation field.
- Lane M: differential Ax route for the restricted finite |I|+1 mixed-rank clause.
- Lane PP: full paired independence, with PP-B1b open.

None of these lanes may be imported into the universal theorem without a
proved adapter covering every finite Q-linearly independent tuple in C.

# SCHANUEL — endpoint-calibrated dependency spine

Branch: main  
Goal: universal SCHANUEL (CX)  
Restricted implementation targets: PARTIAL_SCHANUEL and its existing subprograms  
Mode: B-Tier architecture / PRELEAN  
Evidence status: no promotion

## 1. Root goal

For every finite Q-linearly independent tuple z₁,…,zₙ∈C:

  trdeg_Q Q(z₁,…,zₙ, exp(z₁),…,exp(zₙ)) ≥ n.

This is universal classical Schanuel. Existing FDSP₂ results are restricted inputs and do not yet imply this quantifier.

The canonical endpoint inventory and implication audit are in [SCHANUEL_GOAL_SPINE.md](SCHANUEL_GOAL_SPINE.md).

## 2. Existing endpoint lanes

### Lane F — FDSP₂ functional independence

FDSP2_HYPERTRANSCENDENCE_GERMS
→ algebraic independence over C of the full indexed jet/ordinary-derivative germ family
→ selected zero-order branch-value germs f_k are algebraically independent.

FDSP2_CONTINUUM_DILATIONS additionally gives a continuum-indexed independent dilation family over the coefficient field.

Boundary: these are functional/coefficient-field endpoints, not arbitrary numerical realization results. The FDSP₂ repository source is currently classified as an unsubmitted candidate.

### Lane V — numerical value-only specialization

Lane F branch-value independence
→ common-domain analyticity and identity transfer
→ nonzero rational polynomial tests
→ discrete/countable zero sets
→ one countable exceptional set E_V
→ outside E_V, the numerical value sequence z_k is algebraically independent over Q.

This yields rational linear independence and an aleph₀ lower bound for the generated observation field. Together with countable generation, it yields exact aleph₀ transcendence degree. It does not include exp(z_k) in the independent family.

### Lane P — pairwise value/exponential independence

For each nonconstant analytic branch f_k, the pair (f_k, exp(f_k)) is algebraically independent over C. The on-paper proof uses open mapping and exponential-polynomial independence.

Then countably many tests indexed by (k,P), P a nonzero rational polynomial in two variables, yield one countable exceptional set and simultaneous pairwise numerical independence.

This is PAIRWISE_PARTIAL_SCHANUEL, not joint independence across different branch indices. The differential-operator proof of exponential-polynomial independence and its Lean implementation remain open.

### Lane A — restricted finite mixed rank

Lane F
→ Q-linear independence modulo constants
→ meromorphic differential field on Dρ with constants C
→ D(exp f_k)=exp(f_k) Df_k
→ authenticated one-derivation Ax theorem
→ trdeg_C of the finite mixed function field ≥ |I|+1
→ select |I|+1 independent observations
→ countable numerical specialization
→ PARTIAL_SCHANUEL.

The current source has explicit AxFiniteObservationProvider and NumericalSpecializationProvider arguments. Their conditional assembly has historical native build evidence, but the providers themselves are not discharged. Preserve this distinction.

### Lane PP — restricted full paired independence

FDSP₂-specific proof that all {f_k, exp(f_k)} are jointly algebraically independent over C
→ domain transfer
→ countable polynomial tests
→ common exceptional set
→ full finite paired numerical independence
→ PARTIAL_PARTIAL_SCHANUEL.

The existing FDSP₂ germ theorem supplies only f_k, not the joint exponential family. PP-B1a (each individual pair) has an on-paper route; PP-B1b (joint family) remains open. Ordinary one-derivation Ax rank one does not give 2|I|.

## 3. Exact implications

- PARTIAL_PARTIAL_SCHANUEL ⇒ PARTIAL_SCHANUEL.
- PARTIAL_PARTIAL_SCHANUEL ⇒ PAIRWISE_PARTIAL_SCHANUEL.
- PARTIAL_SCHANUEL does not imply full paired independence.
- Pairwise independence does not imply joint independence across indices.
- Universal SCHANUEL gives only the classical |I| bound for a specialized finite tuple once Q-linear independence is known; it does not give the stronger restricted +1 bound.
- No current restricted endpoint implies universal SCHANUEL.

## 4. Universal bridge U — not yet identified

The universal root requires the classical lower bound for arbitrary finite Q-linearly independent tuples in C.

Before proposing a new realization mechanism, inspect the existing endpoints, including FDSP2_CONTINUUM_DILATIONS and the actual parameter maps. Cardinality continuum is not surjectivity onto C and does not establish exact tuple realization.

The current generic specialization theorem applies outside a countable exceptional set. It does not automatically apply at an arbitrary prescribed point.

U remains OPEN as a new universal theorem obligation. Its exact mathematical route is not yet established. Do not designate exact realization as the default route or assume a parameter-surjectivity lemma.

## 5. Work order

1. Finish Lane V and its countable transcendence-degree capstone.
2. Finish Lane P as a distinct pairwise endpoint.
3. Discharge Lane A for PARTIAL_SCHANUEL's restricted +1 bound.
4. Investigate Lane PP-B1b independently.
5. Audit all existing FDSP₂ parameterization endpoints for a genuine universal bridge U.
6. Formulate and prove U before claiming universal SCHANUEL.

## 6. Evidence

This is a dependency recalibration only. It does not alter source declarations, historical requests, provider assumptions, or evidence status. No compilation or worker submission is made.
