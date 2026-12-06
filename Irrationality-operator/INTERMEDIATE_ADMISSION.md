# Dual concurrent intermediate admission

## Scope and workers

Current target: HVR_LACUNARY_FAMILY_IRRATIONALITY in Irrationality-operator.
Source branch: main. Native work-check route: private randogelist/test/main.
Workers: leaner-e-05 and leaner-e-09. The user authorized choosing a comparatively
lightly assigned second worker on 2026-12-06. Recent scheduler request history
supports 09; this is not a claim of live idleness or measured overlap.
The overarching MMSM goal and provider pin are unchanged.

## Required order

1. Identify a finite local spine and its exact edge endpoints.
2. Loop over its edges first. Prepare complete edge sources, publish them,
   then submit independent edge requests in two-worker batches.
3. Loop over its bridges next. Before constructing a bridge, verify that both
   endpoint modules and declarations exist at its bound source revision.
   Every bridge imports those two modules explicitly.
4. Start dependent work after successful producers when their receipts are
   available. Lake also enforces successful imports before bridge elaboration.
5. Emit !=! only after the exact bridge has a matching successful native
   work-check, with its explicit hypotheses stated. Then continue the next
   eligible pair or the next local spine.

Source existence, request publication, native work pass, final certification,
database admission and binary publication are distinct. A submitted edge can
exist as a source candidate before its native result is known. Missing result
evidence remains UNKNOWN. Source preparation does not establish a proof pass.
This corrects the earlier assistant-added restriction that prohibited even
bridge source construction until separate edge receipts had been obtained.

No polling, automatic retries, assistant-local Lean/Lake/kernel execution,
explicit hashing, Netcup fallback or GitHub-hosted Lean compilation.
Read a result once when specifically authorized; keep exact request, worker,
source, target and native exit/phase binding. Existing requests stay immutable.

## Edge pass

All edges are independent of other edge modules. Core and LacunaryCore contain
shared definitions and interfaces only. Declarations use namespace
IrrationalityOperator.Intermediate.

| Edge | Lake target | Endpoint | Evidence |
| --- | --- | --- | --- |
| E01 | +Intermediate.Edge01:leanArts | E01_integer_form_soundness | Native work pass |
| E02 | +Intermediate.Edge02:leanArts | E02_scaled_tail_to_integer_forms; E02_exact_prefix_rational; E02_exact_denominator_clearing | Native work pass |
| E03 | +Intermediate.Edge03:leanArts | E03_cofinal_support_positive_tail; E03_eventually_zero_exact_prefix; E03_not_cofinal_eventually_zero | Native work pass |
| E04 | +Intermediate.Edge04:leanArts | E04_envelopes_to_tail_admission | Native work pass |
| E05 | +Intermediate.Edge05:leanArts | E05_lacunary_denominator_envelope | Native work pass |
| E06 | +Intermediate.Edge06:leanArts | E06_lacunary_envelope_product_vanishes | Native work pass |
| E07 | +Intermediate.Edge07:leanArts | E07_lacunary_term_envelope; E07_lacunary_summable | Native work pass; worker 05 |
| E08 | +Intermediate.Edge08:leanArts | E08_lacunary_tail_envelope | Native work pass; worker 09 |

Exact native observations for E01-E08 are recorded in ADMISSION_EVIDENCE.json.
They were inspected once with user authorization on 2026-12-06. All eight logs
contain a Built Intermediate.EdgeXX line and a matching finished/build
record with exit_code 0. No result has been inferred merely from Actions'
overall conclusion or a cache probe.

For b >= 2, d >= 3, c >= 0 and e > 0, define

    A_j = e*w_j, B_j = e*b^(d^j)+c,
    U_n = (e+c)^n exp(((d^n-1)/(d-1))*log b),
    V_n = 2 exp(-(3/4)*d^n*log b).

E05 supplies Q_n <= U_n; E06 supplies eventual U_n V_n < epsilon.
E07 uses log(1+w_j)/d^j -> 0 to provide summability and the eventual term
majorant exp(-(3/4)*d^j*log b). E08 takes that eventual bound and summability
as explicit inputs, independently proving the actual tail <= V_n.
Its geometric ratio is at most 1/b <= 1/2 for every index, so the same cutoff
works. The E07/E08 endpoints introduce no additional analytic assumption.

## Bridge pass

| Bridge | Required existing endpoints | Exact result |
| --- | --- | --- |
| B01 | E01 + E02 | Positive denominators and TailAdmission imply irrationality; ExactPrefix implies non-irrationality |
| B02 | E03 + E04 | Summability, positive denominators and explicit EnvelopeInputs turn cofinal support into TailAdmission; noncofinal support gives ExactPrefix |
| B03 | B01 + B02 | Under the same explicit analytic inputs, actual-series irrationality iff CofinalSupport |
| B04 | E05 + E06 | Concrete EnvelopeInputs from the explicit actual-tail estimate |
| B05 | E07 + E08 | Growth hypothesis supplies actual summability and actual-tail estimate |
| B06 | B04 + B05 | Complete concrete analytic provider from the parameter and growth hypotheses |
| B07 | B03 + B06 | Concrete lacunary-family irrationality iff cofinal nonzero multiplicities |

B01, B02 and B04 have matching successful producer work-checks available.
Bridge01, Bridge02 and Bridge04 sources are now prepared after checking all
endpoint modules at source f653a45b8df30d0ca455cfe008254dec41124063.
The first bridge request pair is B01/B02 on workers 05/09.
B01 and B02 now have matching successful native work-checks at source
3ed0f71e1357fd23d5de4dc510c724c6efe6cf3d (run 47658697636).
Their !=! signals are scoped to the explicit hypotheses listed above.
B03, B05, B06 and B07 sources are prepared; their checks are still pending.

B01/B02/B03 and B04 retain their listed hypotheses. B06/B07 are intended
to remove the former external analytic-provider premise through proved
parameter-specific edges. This is not a claim about actual Dirichlet-zero
spectral values, transcendence, final theorem certification or database supply.

## Current edge-pair submission

Source: f653a45b8df30d0ca455cfe008254dec41124063
Scheduler publication: 0eb6fee6874c05576677188e4b51c424d4995f75

- E07: irrationality-edge-07-f653a45b-e05-r1; leaner-e-05
- E08: irrationality-edge-08-f653a45b-e09-r1; leaner-e-09

State: FINISHED with native exit_code 0 and phase build for both E07 and E08.
Run 47658535729; exact request-bound observations are in ADMISSION_EVIDENCE.json.

## First bridge-pair submission and result

Source: 3ed0f71e1357fd23d5de4dc510c724c6efe6cf3d
Scheduler publication: f8b4f170da39f658ac988bb021df3765f6439c96

- B01: irrationality-bridge-01-3ed0f71e-e05-r1; leaner-e-05; native work pass
- B02: irrationality-bridge-02-3ed0f71e-e09-r1; leaner-e-09; native work pass

The next eligible bridge pair is B04/B05, then B03/B06, then B07.
Both source prerequisites are checked before each construction and all observed
producer results are successful before these dependent submissions.
