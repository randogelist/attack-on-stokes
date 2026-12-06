# Dual concurrent intermediate admission

## Local spine and execution rule

Local targets: HVR_LACUNARY_FAMILY_IRRATIONALITY, the concrete cubic witness,
and the infinite witnessed cubic family, in Irrationality-operator on main.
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

Completed on 2026-12-06: the expanded local graph has twelve edges, thirteen
bridges, and zero open bridges, with matching successful native work checks
for all twenty-five nodes. The original eight-edge/seven-bridge family
finishes at B07. The concrete constant adds E09/E10 and B08/B09. The infinite
witnessed family adds E11/E12 and B10-B13: all bases b >= 2 are covered,
their values strictly decrease, and every member has explicit integer witnesses.
All thirteen bridge signals were emitted.

The exact observations are recorded in ADMISSION_EVIDENCE.json. Every claimed
pass includes the exact request, source commit, worker, module target,
run/attempt, a Built Intermediate... line, and finished/build with exit code 0.
The companion ADMISSION_SPINE.json records the dependency graph and submission
order. A cache probe or overall workflow conclusion alone is not a pass.

## Edge pass

All edges are independent of other edge modules. Core, LacunaryCore,
ConcreteCore and CubicFamilyCore contain shared definitions and interfaces. Namespace: IrrationalityOperator.Intermediate.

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
| E09 | Constant unit-weight hypotheses for the explicit cubic series | Native work pass |
| E10 | Nested integer denominators and exact concrete prefix clearing | Native work pass |
| E11 | Uniform nested denominators and exact prefixes for all bases b >= 2 | Native work pass |
| E12 | Strict decrease of every cubic summand with the integer base | Native work pass |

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
| B08 | E09 + B07 | Convergence and irrationality of the explicit cubic series | [Native work pass](https://github.com/randogelist/test/actions/runs/47662343281/job/146122541982) |
| B09 | E10 + B08 | Irrational value with explicit integer approximants and positive all-index error bounds | [Native work pass](https://github.com/randogelist/test/actions/runs/47662586218/job/146123312634) |
| B10 | E09 + B07 | Convergence and irrationality for every integer base b >= 2 | [Native work pass](https://github.com/randogelist/test/actions/runs/47664082604/job/146128064027) |
| B11 | E11 + B10 | Uniform explicit integer witnesses and all-index tail bounds | [Native work pass](https://github.com/randogelist/test/actions/runs/47664355781/job/146128893153) |
| B12 | E12 + B10 | Strict decrease, injectivity, and an infinite range of irrational values | [Native work pass](https://github.com/randogelist/test/actions/runs/47664355781/job/146128893187) |
| B13 | B11 + B12 | Complete infinite family with an integer witness for every member and precision index | [Native work pass](https://github.com/randogelist/test/actions/runs/47664610390/job/146129688797) |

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
B03-B07 source: 90544e9d27c95ad6648e8546d6faf2c19d0193e7.
Prerequisite Lean sources are unchanged across these additive revisions.
All immutable request IDs and scheduler commits are in ADMISSION_EVIDENCE.json.

Lean: leanprover/lean4:v4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.
Scheduler: private randogelist/test/main; native E-backed Leaner workers only.
Existing outputs and compatible caches remain on E:.


## Concrete cubic witness extension

The explicit specialization is

    alpha = sum_(j >= 0) 1/(2^(3^j)+1).

Set a_n=2^(3^n), q_n=a_n+1, p_0=1 and
p_(n+1)=(a_n^2-a_n+1)*p_n+1. The new final endpoint combines
Irrational alpha with, for every n,

    0 < q_n*alpha-p_n <= 3/4^(3^n).

[CONCRETE_WITNESS.md](CONCRETE_WITNESS.md) contains the statement, arithmetic
derivation, numerical values, and the exact boundary of the formal source.

```mermaid
flowchart TD
  E09["E09: unit weights"] --> B08["B08: explicit irrationality"]
  B07["B07: family theorem"] --> B08
  E10["E10: nested denominators"] --> B09["B09: integer witness"]
  B08 --> B09
```

E09/E10 were first submitted together on workers 05/09. The first E09
attempt diagnosed an indexed constant-positivity goal that `decide` could
not close. A one-line normalization correction was published and submitted
under a fresh request, and the corrected edge passed. B08's first native
attempt required an explicit equality between the scaled unit-weight function
and the constant-one function; its correction also received a fresh source and
request. Both original diagnostics remain recorded. B08 uses E09 and B07; B09 uses
E10 and B08. Both prerequisite source modules existed before each bridge
was constructed.

The concrete extension is complete: E09, E10, B08 and B09 all have matching
native work passes. Before each bridge submission, both prerequisite native
results were checked. B08 and B09 each received !=! after their own exact
successful build observation. There are zero open bridges in this extension.

E10 source: ade833873a8227a2acebab340048cd5891ded853.
Corrected E09 source: 266ccea12ebe0bd67834c7c34b8bdba690ff2d8c.
B08/B09 source: be0fc3d4c0a4992284678a83eb93f124cfe74c8f.
All exact requests, attempts and source bindings are retained in
ADMISSION_EVIDENCE.json.


## Infinite witnessed cubic family

For every natural base b >= 2, let

    alpha_b = sum_(j >= 0) 1/(b^(3^j)+1).

Every member is irrational and has explicit integers p_(b,n), q_(b,n)>0
with 0 < q_(b,n)*alpha_b-p_(b,n) <= 3/b^(2*3^n) for every n.
The values strictly decrease with b. The reindexing b=k+2 has an infinite
range, and its first member is exactly the prior concrete constant.
[WITNESSED_FAMILY.md](WITNESSED_FAMILY.md) gives the full statement and
arithmetic certificate.

```mermaid
flowchart TD
  E09["E09: unit weights"] --> B10["B10: uniform irrationality"]
  B07["B07: family theorem"] --> B10
  E11["E11: integer prefixes"] --> B11["B11: uniform witnesses"]
  B10 --> B11
  E12["E12: term comparison"] --> B12["B12: distinct values"]
  B10 --> B12
  B11 --> B13["B13: infinite witnessed family"]
  B12 --> B13
```

E11/E12 were submitted together on workers 05/09. B10 uses the existing
E09 and B07 passes. B11/B12 were then submitted together, each after both
of its prerequisite results were confirmed. B13 joins those two branches.
The source modules for both inputs existed before each bridge construction.

The extension is complete: all six new modules passed their first native
submissions, and all four bridge signals were issued after matching successful
builds. There are zero open bridges in this extension. All four bridge sources
are pinned at cb11e8d80a5bb54ac7be5700220247a011583c47;
E11/E12 are pinned at c1e729cdfe8b92b2da0af4ffdcc2da5fe35f1a73.
The observations and immutable requests are in ADMISSION_EVIDENCE.json.

## Evidence boundary

These are native intermediate work checks. Final certification, a separate
axiom audit, database admission and theorem-binary publication are distinct
gates. The production dual-compiler coordinator is not connected by these
requests. No provider pin, overarching MMSM goal or AHVR spectral target changed.

Results were inspected once per request with the user's explicit approval.
No CI/GitHub polling, automatic resubmission, assistant-local Lean/Lake/kernel
execution, explicit hashing or fallback host was used.
