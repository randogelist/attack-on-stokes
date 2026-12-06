# Zeta(3): asymptotic spine, edges before bridges

Date: 2026-12-06. Branch: main. Scope: B-Tier intermediate native work.
Assigned workers: E3 and E4. Provider observation remains
`286f544daf68c3dbb0aba5f3493f105d92157d78`.

The user requested dual concurrent intermediate admission, with a first
loop over independently existing edges and a second loop over bridges.
The `!=!` signal is reserved here for a particular bridge after its exact
target passes on both assigned workers. It is not a final certification
or an assertion of irrationality closure.

## First loop: independent edges

| ID | Module | Exact mathematical output | Current evidence |
|---|---|---|---|
| E1 | Zeta3ErrorEnvelopeEdge | Actual-root deficit: 0 < 1 - n^4(zeta(3)-r_n) < 6/n for n>=1 | Module and diagnostics built on both workers at b99a5609 |
| E2 | Zeta3AsymptoticSqueezeEdge | A deficit bounded by 6/n tends to zero; quartic scaling with limit one implies the unscaled error tends to zero | Two missing natural-number binder annotations repaired after native diagnostics; new result pending |
| E3 | Zeta3RichardsonEdge | Exact cancellation of the quartic term and a strictly positive quintic corrected error | Module and diagnostics built on both workers at b99a5609 |
| E4 | Zeta3ChristoffelEdge | The all-ones inverse moment quadratic form equals the reciprocal distance from the rational root | Prepared; native result pending |

All four are included in `Zeta3AsymptoticEdgesWorkCheck`. The two requests
bind the same exact source and target separately to E3 and E4. No new
bridge module is included in this edge submission.

E1 depends on the existing all-order analytic enclosure, which passed on
both workers at `546af6e9f3321f79d996a0de4e71e41eded00e26`. Its roots remain
the original `determinantRoot 3 n`. E2 and E3 import no project zeta
theorem or arithmetic admission. No finite order-five/order-seven
certificate is imported by any of these edges.

First batch: source `b99a5609705b29ed1a51ceeec735892ad420c31e`,
run `47657651071`, attempt 1. Both whole-target exits were 1 because E2
failed; E1 and E3 built successfully and printed their standard axiom
dependencies. Exact evidence is in `ZETA3_ASYMPTOTIC_EDGES_NATIVE_R1.json`.
No failed whole-target result is promoted to a full edge-batch pass.

## Second loop: bridge prerequisites

| Bridge | Required edges | Intended exact output | State |
|---|---|---|---|
| B1 | E1 and E2 | n^4(zeta(3)-r_n) -> 1, and r_n -> zeta(3) | Not constructed; waits for both edge results |
| B2 | E1 and E3 | A rational corrected Richardson sequence s_n with 0 < zeta(3)-s_n < 3/(5 n^5) for every n>=1 | Not constructed; waits for the edge loop to complete |
| B3 | E4 and B1 | Actual Christoffel reciprocal divided by n^4 tends to one | Not constructed; waits for both prerequisites |

The construction and native check of a bridge are separate from existence
of its endpoints. A failed or missing endpoint observation blocks that
bridge; successful independent edges are retained.

## Mathematical derivation for E3

Write e_n=x-r_n and delta_n=1-n^4 e_n. If
0<delta_n<6/n and 0<delta_(2n)<3/n, then

    R_n=(16 r_(2n)-r_n)/15,
    n^5(x-R_n)=n(delta_n-delta_(2n))/15,
    -1/5 < n^5(x-R_n) < 2/5.

Consequently the entirely rational correction

    s_n=R_n-1/(5n^5)

satisfies 0<n^5(x-s_n)<3/5. This is an all-order acceleration derived
from the quantitative asymptotic envelope. It does not assert an
unproved expansion beyond the envelope or an estimate for reduced
denominators.

## Remaining global obligation

The asymptotic and acceleration bridges do not establish arithmetic
cofinality. An unconditional independent irrationality proof still needs
a proved global arithmetic mechanism for the actual rational sequence
or another fully constructed sequence. No known irrationality theorem,
research axiom, or `sorry` supplies that obligation here.

Native outputs remain on the authorized E workers. No local Lean, Lake,
kernel execution, explicit hashing, or CI polling is used.
