# Zeta(3): asymptotic spine, edges before bridges

Date: 2026-12-06. Branch: main. Scope: B-Tier intermediate native work.
Assigned workers: E3 and E4. Provider observation remains
`286f544daf68c3dbb0aba5f3493f105d92157d78`.

The user requested dual concurrent intermediate admission, with a first
loop over independently existing edges and a second loop over bridges.
The `!=!` signal is reserved here for a particular bridge after its exact
module and diagnostic target build on both assigned workers. A successful
module inside a partially failed joint batch is reported with that scope;
it does not promote the failed joint target. It is not a final certification
or an assertion of irrationality closure.

## First loop: independent edges

| ID | Module | Exact mathematical output | Current evidence |
|---|---|---|---|
| E1 | Zeta3ErrorEnvelopeEdge | Actual-root deficit: 0 < 1 - n^4(zeta(3)-r_n) < 6/n for n>=1 | Dual native edge pass at eb5d89e1; unchanged successful module from b99a5609 |
| E2 | Zeta3AsymptoticSqueezeEdge | A deficit bounded by 6/n tends to zero; quartic scaling with limit one implies the unscaled error tends to zero | Dual native edge pass at eb5d89e1 after two natural-number binder annotations |
| E3 | Zeta3RichardsonEdge | Exact cancellation of the quartic term and a strictly positive quintic corrected error | Dual native edge pass at eb5d89e1; unchanged successful module from b99a5609 |
| E4 | Zeta3ChristoffelEdge | The all-ones inverse moment quadratic form equals the reciprocal distance from the rational root | Dual native edge pass at eb5d89e1 |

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

Second batch: source `eb5d89e1f9e5a1e9c5839eae8377284dda61b26d`,
run `47658038876`, attempt 1; E3 job `146108994887`, E4 job `146108994936`.
Both exact whole-target builds finished with exit 0. E2 and E4 were newly
built; E1 and E3 retained their unchanged previously built sources.
See `ZETA3_ASYMPTOTIC_EDGES_DUAL_NATIVE_PASS.json`. The edge loop completed
before construction of any new bridge source.

## Second loop: bridge prerequisites

| Bridge | Required edges | Intended exact output | State |
|---|---|---|---|
| B1 | E1 and E2 | n^4(zeta(3)-r_n) -> 1, and r_n -> zeta(3) | Dual native bridge pass at 29a745fa; !=! emitted |
| B2 | E1 and E3 | A rational corrected Richardson sequence s_n with 0 < zeta(3)-s_n < 3/(5 n^5) for every n>=1 | Dual native bridge pass at 29a745fa; !=! emitted |
| B3 | E4 and B1 | Actual Christoffel reciprocal divided by n^4 tends to one | Prepared after exact E4 and B1 dual passes; native result pending |
| B5 | B1 and the existing cofinal doubling map argument | n^4(r_(2n)-r_n) tends to 15/16 | Prepared after exact B1 dual pass; native result pending |
| B4 | E1 and the existing pinned Mathlib rational-denominator theorems | One-root rational compensation u_n=r_n+1/n^4, strict quintic upper error and denominator dividing lcm(den(r_n),n^4) | Dual native bridge pass at 29a745fa; !=! emitted |

B1, B2, and B4 are included in `Zeta3AsymptoticBridgesWorkCheck`.
B3 is absent until the exact B1 bridge result passes on both workers.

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

## First bridge-batch diagnostics

Source `3d06daeeaa17d7762eda4a28de8bf359298521c7`, run
`47658945055`, attempt 1. Both whole-target exits were 1. B2 and its
work-check module built on both workers and emitted all five standard
axiom reports; the scoped `!=!` signal was emitted for B2 alone. B1
needed an explicit higher-order definitional conversion in its unscaled
limit transfer. B4 needed an explicit local denominator rewrite. Those
two final proof steps are repaired for a fresh immutable submission.
B2 source remains unchanged; B3 remains unconstructed until B1 passes.
See `ZETA3_ASYMPTOTIC_BRIDGES_NATIVE_R1.json`.

## First bridge loop accepted

Source `29a745fa6e566500739f54168bb78cd4c0466b29`, run
`47659734140`, attempt 1; E3 job `146114345646`, E4 job `146114345666`.
Both exact whole-target builds finished with exit 0. B1 and B4 were newly
built; B2 retained its unchanged successful source. New reported axiom
dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`.
The B1 and B4 `!=!` signals were emitted, completing this bridge loop.
Only then was construction of B3 and B5 started. Exact evidence is in
`ZETA3_ASYMPTOTIC_BRIDGES_DUAL_NATIVE_PASS.json`.

## Remaining arithmetic edge

`ZETA3_GLOBAL_ARITHMETIC_GAP.md` gives the precise open reduced-gcd and
shifted-residue alternatives. The generic real asymptotics and both
Christoffel readouts also occur in a fully specified rational polynomial
countermodel. That countermodel does not have the reciprocal-cube moments.
An irrationality bridge still lacks a proved edge using those specific
moments to control cancellation or residues. No completion signal is
attached to that missing edge.

## Continuing bridge-loop target

`Zeta3StructuralAsymptoticWorkCheck` includes B3 and B5. B3 proves
K_n=1/(zeta(3)-r_n), where K_n is the actual all-ones inverse moment
quadratic form, then K_n/n^4 -> 1. B5 proves the exact all-order block
identity n^4(r_(2n)-r_n)=scaledError(n)-scaledError(2n)/16, then its
limit 15/16. Both source files were prepared only after B1 passed.
Their matching native results are still pending in this source revision.
