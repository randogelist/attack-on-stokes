# Zeta(3): cube structure, refined enclosure, and a paired alternative

Branch: main. Target: B-Tier. Date: 2026-12-06.
Assigned native workers: E3 and E4.

This continues the accepted four-edge, five-bridge
[asymptotic spine](ZETA3_ASYMPTOTIC_SPINE.md).
The original target remains an independent irrationality proof using the
actual reciprocal-cube structure. Its cofinal arithmetic certificate is open.

## Independent edge loop: E5--E8

All four new edges have matching native work passes at source
`46c70e63b5b64216d3df87755665e918dc6c3031`.

| Edge | Module | Accepted content |
|---|---|---|
| E5 | `Zeta3EulerOperatorEdge` | Actual polynomial operator E(p)=X*p'+p, its coefficient action, iterates, and cubic differential expansion |
| E6 | `Zeta3ReciprocalMomentEdge` | Rational linear moments L_s(X^i)=1/(i+1)^s, finite readouts, shifts, and uniqueness from monomial moments |
| E7 | `Zeta3ShiftedBetaOptimizerEdge` | Explicit normalized optimizer of 1/[2(i+j+2)(i+j+3)] in every finite dimension |
| E8 | `Zeta3ShiftedComparisonEdge` | Positive Cauchy-product remainder and finite telescoping upper comparison |

The edge modules do not import each other. E7 reuses the already accepted
finite beta residues; E8 reuses the already accepted Cauchy positivity.

Joint target: `+OddZetaConditional.Zeta3CubeStructureEdgesWorkCheck:leanArts`.
Run: `47664371266`, attempt 1.

| Worker | Job | Terminal native result |
|---|---|---|
| E3 | [146128921655](https://github.com/randogelist/test/actions/runs/47664371266/job/146128921655) | build exit 0 |
| E4 | [146128921640](https://github.com/randogelist/test/actions/runs/47664371266/job/146128921640) | build exit 0 |

All 25 reported declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The exact bindings are retained in
[ZETA3_CUBE_STRUCTURE_EDGES_DUAL_NATIVE_PASS.json](ZETA3_CUBE_STRUCTURE_EDGES_DUAL_NATIVE_PASS.json).

## Bridge construction gate

The edge gate opened only after the two matching terminal native results
were observed. B6 and B7 are constructed after that gate.

| Bridge | Previously existing prerequisites | Intended conclusion | Current evidence |
|---|---|---|---|
| B6 | E5 + E6 + existing canonical annihilator | Euler moment ladder, cubic endpoint identity, uniqueness, and an inhomogeneous equation for the actual annihilator | DUAL_NATIVE_WORK_PASS; `!=!` |
| B7 | E7 + E8 + existing moment-series/minimum/lower bound | Strict refined actual-root enclosure, exact interval width, and midpoint error bound | DUAL_NATIVE_WORK_PASS; `!=!` |

Joint bridge target: `+OddZetaConditional.Zeta3CubeStructureBridgesWorkCheck:leanArts`.
The two WorkChecks request eighteen exact theorem signatures and axiom reports.
Both bridges have matching work passes at source
`27cc8a46ca221e8a2264b669e6b19f20bec719fc`, run `47665871748`, attempt 1.

| Worker | Job | Terminal native result |
|---|---|---|
| E3 | [146133646974](https://github.com/randogelist/test/actions/runs/47665871748/job/146133646974) | build exit 0 |
| E4 | [146133646901](https://github.com/randogelist/test/actions/runs/47665871748/job/146133646901) | build exit 0 |

B6 and its WorkCheck were newly built in the first round, producing eleven
standard-axiom reports on each worker. The joint first round failed only at
B7's final midpoint normalization. After the exact algebraic repair, the
second round newly built B7 and its WorkCheck, produced seven standard-axiom
reports on each worker, and passed the joint target while reusing unchanged
B6. No joint pass was claimed for the failed round. The complete bindings,
repair, and inherited module evidence are retained in
[ZETA3_CUBE_STRUCTURE_BRIDGES_DUAL_NATIVE_PASS.json](ZETA3_CUBE_STRUCTURE_BRIDGES_DUAL_NATIVE_PASS.json).

These are intermediate native work passes. The markers belong to these
named bridges and do not close the independent irrationality target.

```mermaid
flowchart TD
  E5["E5: Euler operator"] --> B6["B6: actual moment identity"]
  E6["E6: reciprocal moments"] --> B6
  E7["E7: shifted optimizer"] --> B7["B7: refined actual enclosure"]
  E8["E8: positive comparison"] --> B7
  B7 --> B8["B8: positive Richardson"]
  R["Existing rational Richardson readout"] --> B8
```

### The cube-specific identity

The checked connection is

\[
L_{s+1}(\mathcal E p)=L_s(p),\qquad
L_3(\mathcal E^3p)=p(1).
\]

Among rational linear functionals, the last identity determines all
reciprocal-cube moments by testing monomials. Thus it is an operator
interface for the full cube-moment sequence; it is not itself a new
denominator theorem.

For the canonical annihilator p_n and j<n, the existing equations give
p_n(1)=1 and L_3(X^j*p_n)=0. The accepted bridge therefore yields

\[
L_3\bigl(\mathcal E^3(X^jp_n)-X^jp_n\bigr)=1.
\]

### The refined all-order interval

Write E_n=zeta(3)-r_n. The finite comparison and optimizer support, for n>=1,

\[
\frac1{(n+1)^2(n+2)^2}<E_n<
\frac1{n(n+1)^2(n+2)}.
\]

Its width is exactly

\[
\frac2{n(n+1)^2(n+2)^2},
\]

which is n/[2(n+1)] times the previously accepted width.
The elementary midpoint consequence is

\[
\left|\zeta(3)-r_n-
\frac1{n(n+1)(n+2)^2}\right|
<\frac1{n(n+1)^2(n+2)^2}.
\]

The midpoint error need not be nonzero. An error bound alone is not an
irrationality witness. The strict enclosure, exact width, and midpoint estimate are all covered
by the exact B7 receipt above.

## Continuing after the bridge gate

B8 was constructed only after both B7 work passes. It joins the
accepted refined enclosure to the already existing Richardson readout

\[
R_n=\frac{16r_{2n}-r_n}{15}.
\]

The independently reviewed paper derivation proves

\[
0<\zeta(3)-R_n<\frac4{15n^5},\qquad
\operatorname{den}(R_n)\mid15\operatorname{lcm}
 (\operatorname{den}(r_n),\operatorname{den}(r_{2n})).
\]

**B8: `!=!` — DUAL_NATIVE_WORK_PASS.** Both assigned workers newly built
`Zeta3RefinedRichardsonBridge` and its WorkCheck at source
`36de54fb83cbbd94f1c92353491af3eccffbdf5a`.

Target: `+OddZetaConditional.Zeta3RefinedRichardsonBridgeWorkCheck:leanArts`.
Run `47666763842`, attempt 1.

| Worker | Job | Terminal native result |
|---|---|---|
| E3 | [146136459996](https://github.com/randogelist/test/actions/runs/47666763842/job/146136459996) | build exit 0 |
| E4 | [146136460051](https://github.com/randogelist/test/actions/runs/47666763842/job/146136460051) | build exit 0 |

The four exported declarations are `richardson_error_bounds`,
`richardson_error_pos`, `richardson_error_lt`, and `richardson_den_dvd`.
Each has a matching axiom report containing only `propext`,
`Classical.choice`, and `Quot.sound` on each worker. The denominator theorem
holds even at n=0; the positive-error bounds assume n>=1.

[ZETA3_REFINED_RICHARDSON_DUAL_NATIVE_PASS.json](ZETA3_REFINED_RICHARDSON_DUAL_NATIVE_PASS.json)
retains the exact requests, prerequisite gate and terminal observations.
At this stage, the tracked continuation has eight named edges and eight named bridges
across this map and its predecessor. The
[machine-readable map](ZETA3_CUBE_STRUCTURE_ADMISSION_SPINE.json) preserves
that dependency order and the still-open original arithmetic frontier.

The
[refined asymptotic consequences](ZETA3_REFINED_ASYMPTOTIC_CONSEQUENCES.md)
also give the next-coefficient band [-6,-4], exact positive adjacent-gap
bounds of order n^(-5), and a counterexample to inferring a single next
coefficient or adjacent-gap constant from this enclosure alone.

## A complete alternative on paper

The [paired moment derivation](ZETA3_PAIRED_MOMENT_ARITHMETIC_ROUTE.md)
constructs integer polynomials

\[
P_r(x)=\frac1{(3r)!}\frac{d^{3r}}{dx^{3r}}
\left[x^{4r}(x-1)^{3r}\right]
\]

and explicit rational readouts B_r=A_r*zeta(3)-R_r with

\[
A_r=\sum_{i=0}^{3r}\binom{3r}{i}^2\binom{4r+i}{3r}^2,
\qquad \ell_{4r}^3R_r\in\mathbb Z.
\]

A justified positive triple integral proves

\[
0<B_r<\frac32\,186624^{-r},\qquad
B_r^{1/r}\to186624^{-1},\qquad A_r^{1/r}\to186624.
\]

Using the standard PNT consequence log(ell_N)~N, the positive forms
ell_(4r)^3*B_r tend to zero, with exact root rate e^12/186624<1.
This supplies a complete irrationality argument on paper for that changed
family. The note records the standard analytic and prime-growth inputs,
their role, and the proof of every family-specific estimate.

The parameter family is an exact specialization of Rhin--Viola's
Beukers-type integrals. At zero shift it recovers the Apéry coefficients.
It is not a structurally independent method, and it does not identify
these new approximants with the original determinant roots.

No native acceptance, final certification, database admission, or
theorem-binary publication is claimed for the paired paper derivation.


## Anchored arithmetic continuation

The [next spine](ZETA3_ANCHORED_ARITHMETIC_SPINE.md) records independent
E9/E10 passes followed by B9 construction and dual native passes. The full
tracked continuation now has ten named edges and nine named bridges.
B9 gives the actual anchored three-order family with strict two-sided
quintic bounds and an explicitly conditional local-integrality receiver.

The actual cube-dilation theorem, selected-prime denominator saving,
fixed-filter limitation, and universal-clearing obstructions retain their
separate paper status there. The reduced-denominator subsequence and
independent irrationality conclusion remain open.
