# PARTIAL_SCHANUEL — formalization plan

## Intended public declarations

- PARTIAL_SCHANUEL_FINITE
- PARTIAL_SCHANUEL_COUNTABLE
- PARTIAL_SCHANUEL_BRANCH_ORBIT

## Recommended module layers

1. Definitions:
   - branch shifts h_k;
   - common half-plane D_rho;
   - selected FDSP₂ rows f_k;
   - numerical specialization z_k(s_0).

2. FDSP₂ interface:
   - import the exact public declaration FDSP2_HYPERTRANSCENDENCE_GERMS;
   - extract the subfamily with fixed lambda, derivative orders zero, and distinct shifts;
   - preserve the original FrontdoorCode and admissibility hypotheses.

3. Differential Ax interface:
   - state the exact published one-derivation Ax theorem;
   - require characteristic zero and algebraically closed constant field;
   - require Q-linear independence modulo constants;
   - return the lower bound n+1.
   - Do not introduce a global axiom or silently assume the Ax conclusion.

4. Analytic realization:
   - common connected domain D_rho;
   - meromorphic function field and d/ds;
   - constant-field identification;
   - exponential closure.

5. Specialization:
   - choose n+1 algebraically independent members from each finite family of 2n analytic functions;
   - prove nonzero rational polynomial evaluations are nonzero holomorphic functions;
   - show their zero sets are countable;
   - form one countable exceptional union over all finite I and all rational polynomials;
   - separately exclude zeros of nonzero rational linear combinations of the f_k.

6. Cardinal conclusion:
   - finite lower bound n+1;
   - countably generated upper bound aleph_0;
   - exact infinite transcendence degree aleph_0.

## Lean integration boundary

The current FDSP₂ source is registered in the opt-in library Fdsp2Hypertranscendence. The new package is not yet registered in lakefile.toml.

Do not add an unverified theorem named AxSchanuel as an axiom. The next formalization task is to determine whether the exact Ax theorem can be imported from the pinned Mathlib dependency or must be developed as a separate theorem module with a documented proof.

No changes to the existing FDSP₂ target, FRONTDOOR targets, KingsTheorem target, default Lake target, or provider pin are authorized by this package.

## Evidence stages

- Documentation/source preparation: this amendment.
- Lean source: not yet written.
- Native E-worker submission: not performed.
- Native work pass: not established.
- Final certification / axiom audit: not established.
- Published binary: not established.