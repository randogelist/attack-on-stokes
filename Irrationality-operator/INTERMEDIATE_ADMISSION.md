# Dual concurrent intermediate admission

## Local spine and execution rule

Target: HVR_LACUNARY_FAMILY_IRRATIONALITY, in Irrationality-operator on main.
The user authorized the second worker to be chosen from comparatively lightly
assigned workers; leaner-e-09 was selected to join standing worker leaner-e-05.
Recent request history supported that selection without asserting live idleness.

The work follows two passes. First publish and submit each independent edge.
Then visit the bridges in dependency order. Before constructing a bridge,
check that both source modules and endpoint declarations exist. Before starting
the dependent native work in this completed batch, check the exact successful
producer results. Each bridge imports its two endpoints directly, so Lake
also enforces successful imports before the bridge can elaborate.

Source existence permits bridge preparation. It is not a native pass.
The earlier assistant-added ban on even preparing bridge source before separate
edge receipts was corrected. A bridge receives the signal !=! only after its
own matching native work-check succeeds, scoped to its explicit hypotheses.
Continue immediately along the next eligible bridge or lane.

Independent requests are submitted together when both lanes have ready work;
a free lane can advance as soon as its dependencies pass. E07/E08 and B01/B02
were paired submissions on workers 05/09. B04/B05 were also paired; their native
build phases overlapped by about 18 seconds. This is measured overlap for that
pair, not a general throughput benchmark. B03 then continued on 05 and B06 on
09. B07 joins their results.

## Status

Completed on 2026-12-06: all eight edges and all seven bridges have matching
successful native builds. B07 closes the exact lacunary-family statement
and convergence under the stated parameter/growth hypotheses, without an
external analytic-provider premise. All seven bridge signals were emitted.

The exact observations are recorded in ADMISSION_EVIDENCE.json. Every claimed
pass includes the exact request, source commit, worker, module target,
run/attempt, a Built Intermediate... line, and finished/build with exit code 0.
The companion ADMISSION_SPINE.json records the dependency graph and submission
order. A cache probe or overall workflow conclusion alone is not a pass.

## Edge pass

All edges are independent of other edge modules. Core and LacunaryCore contain
shared definitions and interfaces. Namespace: IrrationalityOperator.Intermediate.

| Edge | Endpoint role | State |
| --- | --- | --- |
| E01 | Integer-form irrationality criterion | Native work pass |
| E02 | Exact denominator clearing and rational finite prefix | Native work pass |
| E03 | Actual-series cofinal support and eventually zero support | Native work pass |
| E04 | Quantitative envelopes imply arbitrarily small scaled tail | Native work pass |
| E05 | Concrete denominator bound Q_n <= U_n | Native work pass |
| E06 | Eventual U_n V_n < epsilon | Native work pass |
| E07 | Growth condition implies term envelope and summability | Native work pass |
| E08 | Term envelope and summability imply actual tail bound | Native work pass |

Each Lake target is +Intermediate.EdgeXX:leanArts. Exact endpoints and source
bindings appear in their modules and evidence records.

For b >= 2, d >= 3, c >= 0 and e > 0,

    A_j = e*w_j, B_j = e*b^(d^j)+c,
    U_n = (e+c)^n exp(((d^n-1)/(d-1))*log b),
    V_n = 2 exp(-(3/4)*d^n*log b).

E07 derives the eventual term estimate from log(1+w_j)/d^j -> 0.
E08's exponential majorant decreases by a factor at most 1/b <= 1/2 at every
index. Its tail bound therefore uses the same eventual cutoff as E07.

## Bridge pass

| Bridge | Two prerequisite modules | Exact result | Native evidence |
| --- | --- | --- | --- |
| B01 | E01 + E02 | Positive denominators and TailAdmission imply irrationality; ExactPrefix implies non-irrationality | [Native work pass](https://github.com/randogelist/test/actions/runs/47658697636/job/146111075622) |
| B02 | E03 + E04 | Summability and explicit envelopes convert support to TailAdmission; noncofinal support gives ExactPrefix | [Native work pass](https://github.com/randogelist/test/actions/runs/47658697636/job/146111075570) |
| B03 | B01 + B02 | Actual-series irrationality iff CofinalSupport under explicit summability and envelope hypotheses | [Native work pass](https://github.com/randogelist/test/actions/runs/47659335059/job/146113076274) |
| B04 | E05 + E06 | Concrete EnvelopeInputs with the actual-tail estimate as explicit input | [Native work pass](https://github.com/randogelist/test/actions/runs/47658991774/job/146111985550) |
| B05 | E07 + E08 | Growth condition supplies summability and the actual-tail estimate | [Native work pass](https://github.com/randogelist/test/actions/runs/47658991774/job/146111985659) |
| B06 | B04 + B05 | Complete analytic inputs from parameter inequalities and growth | [Native work pass](https://github.com/randogelist/test/actions/runs/47659415432/job/146113326031) |
| B07 | B03 + B06 | Convergence and exact lacunary-family irrationality iff cofinal nonzero weights | [Native work pass](https://github.com/randogelist/test/actions/runs/47659711987/job/146114263576) |

Each Lake target is +Intermediate.BridgeXX:leanArts. The edges and bridges
remain reusable at their explicit hypothesis scopes. B06 supplies the analytic
premises needed by the abstract B03 equivalence. B07 also proves convergence
of the original rationally shifted series and the equality with the scaled
integer-denominator series.

```mermaid
flowchart TD
  E12["E01 + E02"] --> B01["B01: arithmetic"]
  E34["E03 + E04"] --> B02["B02: support and tails"]
  E56["E05 + E06"] --> B04["B04: envelope bounds"]
  E78["E07 + E08"] --> B05["B05: convergence and tail"]
  B01 --> B03["B03: abstract equivalence"]
  B02 --> B03
  B04 --> B06["B06: analytic inputs"]
  B05 --> B06
  B03 --> B07["B07: family theorem"]
  B06 --> B07
```

## Source and submission binding

E01-E04 source: 8bfc7a791a99c667e939b70f792863290e58a044.
E05-E06 source: 03ff2f3c95acddf26c3b82de532bb0666d6575f8.
E07-E08 source: f653a45b8df30d0ca455cfe008254dec41124063.
B01-B02 source: 3ed0f71e1357fd23d5de4dc510c724c6efe6cf3d.
Remaining bridge source: 90544e9d27c95ad6648e8546d6faf2c19d0193e7.
Prerequisite Lean sources are unchanged across these additive revisions.
All immutable request IDs and scheduler commits are in ADMISSION_EVIDENCE.json.

Lean: leanprover/lean4:v4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.
Scheduler: private randogelist/test/main; native E-backed Leaner workers only.
Existing outputs and compatible caches remain on E:.

## Evidence boundary

These are native intermediate work checks. Final certification, a separate
axiom audit, database admission and theorem-binary publication are distinct
gates. The production dual-compiler coordinator is not connected by these
requests. No provider pin, overarching MMSM goal or AHVR spectral target changed.

Results were inspected once per request with the user's explicit approval.
No CI/GitHub polling, automatic resubmission, assistant-local Lean/Lake/kernel
execution, explicit hashing or fallback host was used.
