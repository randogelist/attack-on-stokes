# Dual intermediate admission

Status: independent edge sources prepared; no native pass claimed.
Worker permission: leaner-e-05, standing scope Irrationality-operator.
A second worker must be explicitly assigned before physical two-worker concurrency.
No change to the overarching MMSM goal or provider pin.

## Phase 1 — edges

All four modules import Intermediate.Core (definitions and interfaces only);
no edge imports another edge or the earlier monolithic FamilyCertificate.

| Edge | Lake target | Endpoint |
| --- | --- | --- |
| E01 | +Intermediate.Edge01:leanArts | E01_integer_form_soundness |
| E02 | +Intermediate.Edge02:leanArts | E02_scaled_tail_to_integer_forms; E02_exact_prefix_rational; E02_exact_denominator_clearing |
| E03 | +Intermediate.Edge03:leanArts | E03_cofinal_support_positive_tail; E03_eventually_zero_exact_prefix; E03_not_cofinal_eventually_zero |
| E04 | +Intermediate.Edge04:leanArts | E04_envelopes_to_tail_admission |

All declarations reside in IrrationalityOperator.Intermediate.
The four independent edge checks precede any bridge submission. Keep separate
request IDs and native receipts, even if only one assigned worker is available.
E04 consumes explicit analytic inequalities, not an irrationality hypothesis.

## Phase 2 — bridges (gated, not submitted)

B01 (E01 + E02): given positive denominators, TailAdmission A B x
implies Irrational x. ExactPrefix A B x implies not Irrational x.
The planned module imports Edge01 and Edge02 only.

B02 (E03 + E04): given positive denominators, Summable (seriesTerm A B),
and EnvelopeInputs A B (seriesValue A B) U V, cofinal support implies
TailAdmission A B (seriesValue A B). Noncofinal support implies
ExactPrefix A B (seriesValue A B).
The planned module imports Edge03 and Edge04 only.

B03 (B01 + B02): under the preceding denominator, summability and envelope
hypotheses, Irrational (seriesValue A B) iff CofinalSupport A.
The planned module imports the two bridge modules, then specializes to
A_j=e*w_j, B_j=e*b^(d^j)+c and the lacunary envelope provider.

No bridge is eligible until both exact prerequisite modules have matching
successful native results for compatible source and dependency revisions.
A source commit or submitted request alone does not establish an edge pass.
A corrected prerequisite must be rechecked before dependent bridge admission.
No speculative bridge build, automatic retry, or CI/GitHub polling.
The signal !=! is reserved for a matching successful bridge work-check,
scoped to its explicit hypotheses. It is not a final certificate, axiom audit,
database admission, or proof of the external analytic provider.

Use the private Test scheduler and native E-backed Leaner workers only.
Retain existing source, cache, requests and evidence. No assistant-local Lean.

## Additional independent analytic edges (second sweep)

The original E01–E04 module sources are unchanged. The new modules import
LacunaryCore (which imports Core and defines the concrete envelopes), not
any admitted or pending edge.

| Edge | Lake target | Endpoint |
| --- | --- | --- |
| E05 | +Intermediate.Edge05:leanArts | E05_lacunary_denominator_envelope |
| E06 | +Intermediate.Edge06:leanArts | E06_lacunary_envelope_product_vanishes |

For b >= 2, d >= 3, c >= 0 and e > 0, the concrete envelopes are

    U_n = (e+c)^n exp(((d^n-1)/(d-1))*log b)
    V_n = 2 exp(-(3/4)*d^n*log b).

E05 proves the denominator envelope by induction: the geometric budget
increases by d^n at the successor and each factor e*b^(d^n)+c is bounded
by (e+c)*b^(d^n).
E06 proves the eventual small-product condition: the logarithmic margin
3/4 - 1/(d-1) is at least 1/4; the linear cost n*log(e+c) is o(d^n).
These two results have no external analytic premise beyond parameter
inequalities. They remain unverified Lean candidates until matching native
receipts are obtained.

The planned B04 (E05 + E06) supplies the denominator and small-product
fields of EnvelopeInputs for the concrete lacunary family. It must not be
constructed or submitted as a bridge before its two inputs pass.
Later combining B04 with the summability and actual tail-bound provider
will replace the corresponding external inputs of the family closure.
B01, B02 and B03 retain their original admission gates.
