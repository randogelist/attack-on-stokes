# RHRED at the URH receiver

**[24 of 24 applications passed on Leaner 7](RESULTS.md).**
For these receivers use `RHRed.RadialOrbit.closedRH`. It adds 97,228
nodes to each receiver and saves 27,574,533 against the standalone
winner. The principal application has no remaining hypotheses. Both
selected URH applications remain conditional.

The separate package `rh-red/urh-receiver` targets Lean 4.33.0.
It reads the [R03 receiver](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean)
and the [selected applications](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean)
introduced at `48fada7c1`. The two upstream packages keep their original
defaults and dependency locks.

## What the proof supplies

[Receiver.lean](RHRedURH/Receiver.lean) starts with the literal Mathlib
proposition `RiemannHypothesis`. Its three applications have different
conclusions. Compare proofs only within a row.

| Application in [RHRedURH.lean](RHRedURH.lean) | Contribution of ordinary RH | Inputs still required |
|---|---|---|
| `radialPrincipal` | [O03 input](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO03Grand/Spine/Completion.lean) at xi, the [ordered principal moment match](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrincipal.lean) and [WX06 budget](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Mean.lean) | None for the literal xi object. Identifying a selected label is separate. |
| `radialSix` | The xi factors in mixed Grand rows reach [the six-root receiver](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSplitPNT/main.lean) via `R03.canonical_of_six selectedFamilies`. | O01 tower background and O02 fourth-power estimate on the same tower, mixed O03 rows with the remaining completed inputs, two residual GL(1) models, degree-one GRH and the motivic sector. |
| `radialCofinal` | The xi factors join standard products in O03. [Direct descent](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO01Artin/Spine/Cofinal.lean) supplies the literal field branch. | Tail factors, cofinal matches, mixed Grand rows with standard products, the two residual models, motivic identification and products, and Grand RH on the common universe. |

For a Grand label without a character presentation, `Mixed` requires one
finite list of marked predicates fixed before the evaluation point. Their
union must give exactly that label's marks. A principal term must agree
with the literal nontrivial zeta zeros in both directions. The other
terms retain their own evidence. The proof uses
[`Completed.prod`](../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandProducts.lean) to construct the
completion of the row. A singleton list admits each old row unchanged.
The equivalence `mixed_iff` makes explicit why allowing the old inputs
alone gives no new arithmetic result.

The selected conclusions use `RHAX00_FAMILY_DATA`. Their hypotheses remain
arguments even when absent from an axiom print. Neither conclusion gives
unconditional URH. The cofinal route gives no split-prime count.

## Measurement

The [ordinary seven-root pass](../CLOSED_PRELEAN.md) left
`TransferDescent.bestRH` first. The [Worker 4 comparison](../../DAI/RHRED_ENDPOINT_OVERLAP_B-TIER.txt)
at `5b3a6d841` measured 93,815,520 LeanExport records for
`RadialCheck.radialRH` against 93,817,709 for that control.
The corresponding node counts were 140,379,878 and 140,382,834.
These counts apply to the standalone proofs.

The target `+RHRedURH.Check:leanArts` imports the three stable applications
and [compares](RHRedURH/Check.lean) eight suppliers in each of the three
receivers. The application indices r0 through r7 are RadialCheck,
TransferDescent, joined, direct orbit, projection, factorial, projected
radial and projected orbit. It retains the first supplier on a tie.

For a fixed receiver theorem with RH as an argument, the comparison
counts each reachable declaration once. With the same scanner on every
root, the reported quantities are

- **Full** = compound nodes reachable from the applied theorem.
- **Marginal** = full minus the receiver theorem's own reachable nodes.
- **Shared** = standalone supplier plus the application declaration minus marginal.

The check guards the conclusion, the retained supplier and receiver,
and the allowed axiom sets. Each application must match its receiver's
axioms. The [full table](measurements.csv) records the source revision,
receiver, application and observed node counts. Exact ERC requires
separate uncompressed exports. A native work check and final
certification are separate.
