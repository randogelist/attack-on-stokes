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
