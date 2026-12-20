# URH from joint grids and residual prime estimates

The [entry module](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/main.lean) concludes
`TheEndOfRH.UNIVERSAL_RH TheEndOfRH.RHAxioms.selectedUniversal`.
The argument uses the selected families throughout. Each row gives a sufficient
set of arithmetic inputs in addition to the common hypotheses below.

| Application | Arithmetic inputs | What the proof constructs |
|---|---|---|
| [selected_joint_readings](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/Spine/Joint.lean#L25) | An image into `S, I`, continuation package `P` and `ResidualProbes P I TwoReadings` | One Grand image with radius bounds for both sectors |
| [selected_joint_characters](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/main.lean#L24) | The same image and package, `cx : AHVRPNT_UNCONDITIONAL` and `ResidualProbes P I CharacterPair` | Both readings using the supplied reconstruction hypothesis |
| [selected_joint_matched_cells](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/main.lean#L38) | `P`, an encoding, a disk match for each Grand object and the cell hypotheses below | The image, Mellin match and residual estimate, using the range of the encoding |

## Common hypotheses

The [joint theorem](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGridCheck.lean#L68) uses the following four
inputs alongside the constructed Grand image. The obligations are numbered
as in the [active register](URH_CONDITIONAL_CLOSURE_B-TIER.txt).

| Input | Obligations | Compatibility requirement |
|---|---|---|
| [Completion](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandDivisor.lean#L89) for each Grand object | WX-I04 | The entire functions identify the actual marks. Their functional equations supply reflection. |
| [JointGrids](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGridJoint.lean#L41) | WX-I01 and WX-I02 | Both covers use the same intermediate Hecke samples. Grand samples use the completions above. Choose finite target lists before the arbitrarily large common refinements. |
| [MixedSupply](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Trace.lean#L236) | WX-I03 | Give the cyclic or trace comparison for every finite Hecke object outside the literal singleton case. |
| [OrderCase](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Orders.lean#L102) for each motive | WX-I05 and WX-I07 | Signed orders give right detection and reflection, or detection at every off-line mark. The proof reuses the same Grand arithmetic image. |

## WX-I06 and the exact role of AHVRPNT

Fix `P : PrimeCayleyContinuationInputs S` and `I : Set S.Datum`. For each
datum in [residualImage](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Image.lean#L60) use a single subtraction
`B` with `B 0 = B 1 = 0`. Its centered sequence is

`E(X) = (∑ n ∈ Finset.Icc 2 X, S.vonMangoldt d n) − B(X)`.

The [Mellin identity](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Mellin.lean#L87)
refers to this same sequence and the actual regularized continuation at d.
[Small](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Abel.lean#L12) means that for every ε > 0 there is
C ≥ 0 with |u(X)| ≤ C (X + 1)^ε for every integer cutoff X.

**Why the character test still needs an estimate.**
[CharacterSpan](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Character.lean#L46) permits zero terms.
For any small sequence take the empty list and the sequence itself as remainder.
Conversely [sharp reconstruction](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L100) makes every fixed primitive
character reading small. A finite linear combination and a small remainder
stay small. For the conjugate alternative use the identity between the plus
reading of the conjugate and the minus reading of E.

Hence, given `cx`, the [residual equivalence](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/Spine/Arithmetic.lean#L38) is

`ResidualProbes P I CharacterPair ↔ ResidualProbes P I TwoReadings`.

The implication from the two readings to the character test uses no
reconstruction. Both directions preserve the subtraction and the Mellin
identity. A productive character argument must independently control its
remainder. The [standing axiom](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L106) is distinct from the explicit
argument `cx` in the character application.

## A sufficient estimate at fixed tests

For [MatchedStatistic](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/Spine/Arithmetic.lean#L47) choose the character and the compact
test before varying the cutoff. Prove the [cell discrepancy](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Cells.lean#L27)
and subpower growth of the corresponding prime statistic. The decomposition

`u(X) = −π primeStatistic(χ,X,f) + [u(X) + π primeStatistic(χ,X,f)]`

has a controlled first term by assumption. The cell bound controls the
bracket through the compact correction and a summable majorant.
[Convergence to any finite real limit](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/Spine/Arithmetic.lean#L53) suffices for the first term.
[Primitive reconstruction](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/Spine/Arithmetic.lean#L58) is another sufficient input.
The definition itself does not demand primitivity or a prescribed limit.

For each residual datum, match the plus and minus readings, or match the
plus reading and prove that the entire centered sequence is real. In the
latter case conjugation equates the two readings. This reduction does
not apply to an arbitrary complex sequence.

The [range construction](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/Spine/Joint.lean#L37) uses one encoding for every Grand object.
A disk match transfers each right-hand mark. EulerCenter and SampleCorrection
give the Mellin identity using the same subtraction as the readings.
Only the residual part of the range needs the statistic estimates.
The stronger matching hypotheses and actual selected witnesses remain open.

## What the literal cell comparison costs

This calculation is a paper consequence of the definitions. It is separate
from the twelve Lean reports below.

For one fixed χ and f write `p(X) = primeStatistic χ X f` and let D(X)
denote the factor multiplying K in CellMatch. For every integer X ≥ 2,

`1 ≤ D(X) ≤ C(χ,2) + ∑_{m ≥ 0} (m+1)^(-3/2) = L < ∞.`

Indeed the [local integral](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L119) is nonnegative, and the term m = 0
of the finite sum equals one. The [uniform response bound](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/langlands-assembly/LanglandsAssembly/AHVRPNTCompactCorrection.lean#L227)
and convergence of the series give the upper estimate. Consequently

`CellMatch χ f u ↔ ∃ B ≥ 0, ∀ X ≥ 2, |u(X) + π p(X)| ≤ B.`

For the forward implication take B = K L. Conversely take K = B. The two
initial cutoffs affect neither boundedness nor subpower growth.

If p converges, let A bound |p|. Then a cell comparison bounds |u| by
B + π A for X ≥ 2. Conversely a bound U on |u| gives the discrepancy
bound U + π A. Thus for a fixed primitive χ and test f under the sharp
reconstruction premise, CellMatch is equivalent to uniform boundedness
of u. Subpower growth alone need not imply this boundedness.
For example, log(X+1) is unbounded and is O((X+1)^ε) for every ε > 0.

Use the direct two-reading application when only subpower estimates are
available. Use the fixed-cell application when there is an independent
bounded-discrepancy calculation and a bound on the actual statistic.

## Native evidence

- Source [d6e885347e](https://github.com/randogelist/attack-on-stokes/commit/d6e885347e054d28593185e7b66f6c513aeab6d0)
- Private [Leaner 1 request](https://github.com/randogelist/test/blob/9fe6b9055bd7eb909feb82da638afca74a2ebee7/requests/dai-urh-joint-d6e885347e-e01.json)
- Package `OZDI_asym` on `leaner-e-01` with Lean 4.33.0
- Target `+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHConditionalClosure.main:leanArts`
- [Three type queries and twelve axiom reports](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/main.lean#L53)

The [native job](https://github.com/randogelist/test/actions/runs/50564042514/job/156020943192) finished on 20 December 2026 at 01:29:02 UTC. The controller recorded build exit 0 on attempt 1, slot 01. It built the arithmetic spine, joint spine and entry module. All three printed applications conclude `UNIVERSAL_RH selectedUniversal`.

| Printed declarations | Count | Axioms |
|---|---:|---|
| Arithmetic lemmas | 8 | `propext`, `Classical.choice`, `Quot.sound` |
| Grand image constructor and the three applications | 4 | The same three plus `RHAX00_FAMILY_DATA` |

All twelve reports match the pinned source. None contains `sorryAx` or the standing axiom `ahvrpntUnconditional`. The character application takes the proposition `AHVRPNT_UNCONDITIONAL` as an explicit argument.

The seven selected supplier obligations remain open. A native work check
of the implications does not establish URH or certify the project.

## Reading the arithmetic hypotheses

For fixed S, I and P the freely quantified two-reading condition is equivalent on paper to nonvanishing on the disk for every residual continuation F. The forward implication uses the checked readings and [MellinMatch.disk_nonzero](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Mellin.lean#L93). For the converse take the [subtraction](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06ProbeImage.lean#L31) to equal the entire cumulative prime sum. Both readings vanish, and the holomorphic correction F′/F gives the Mellin identity. This converse already assumes nonvanishing. It supplies no prime estimate.

For a proof from arithmetic, specify the model, transfer, subtraction and analytic correction independently of zero exclusion. A direct alternative starts with the same marked completion used for reflection and tests its logarithmic derivative. See the [B-Tier register](URH_CONDITIONAL_CLOSURE_B-TIER.txt) for the paper derivations.

## One-sided alternative checked by Worker 2

The [extension build](https://github.com/randogelist/test/actions/runs/50569700233/job/156038601804) includes [GrandImage.of_weighted](https://github.com/randogelist/attack-on-stokes/blob/32785d45222a2a0a7cebfc407810febda4772cca/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PrefixImage.lean#L81).
With the same image, P and Mellin identity, put `T(N) = (1/N) ∑_{1 ≤ n < N} Re E(n)`.
It suffices for ∑ over N ≥ 2 of max(−T(N),0) / N^(3/2+ε) to converge for each ε > 0.
Feed this image to [selected_joint_orders](https://github.com/randogelist/attack-on-stokes/blob/32785d45222a2a0a7cebfc407810febda4772cca/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGridCheck.lean#L68) with D, h, M and the motivic orders.
The two declarations have native evidence. The displayed composition is a paper application.
The converse with free subtraction works here as well. See the [register](URH_CONDITIONAL_CLOSURE_B-TIER.txt) for the distinction between an arbitrary witness and a fixed polar term.
