# Selected A-Tier axiom inputs for the ζ(3) spine

These are the existing project axioms selected at the user's request.
Selection does not promote their provenance to a certified unconditional
theorem. The original unconditional ζ(3) package imports none of them.

Source snapshot for the existing donor declarations:
`randogelist/attack-on-stokes@3226f2a9e0e91fdad4a62f0b88f0a75675549361`.
The historical donor copy records
`2ee776e74c45f7ac65e15591e3def12dedebbdbd`.

| Selector in `AttackOnZeta.Zeta3Framework.Inputs` | Exact supplied type | Existing supplier | Intended use and remaining bridge |
| --- | --- | --- | --- |
| `sharpAHVRPNT` | `LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL` | `AHVRPNTSharpCutoff.ahvrpntUnconditional` | Literal prime/zero statistics; fixed-test cofinal denominator adapter remains to prove |
| `principalAHVR` | `LanglandsAssembly.PrincipalAHVR` | `ATierableAxiomEndpoints.principalAHVREndpoint` | Abstract spectral/determinant data; actual character-response and zero-measure identification required |
| `principalAHVRPNT` | `LanglandsAssembly.PrincipalAHVRPNT` | `ATierableAxiomEndpoints.principalAHVRPNTEndpoint` | Abstract weak reconstruction; literal statistics identification required |
| `hvrResolvent` | `LanglandsAssembly.HVRPositiveResolvent` | `ATierableAxiomEndpoints.hvrResolventEndpoint` | Probability/moment data; actual Stieltjes and ζ3 readout alignment required |
| `hvrBernstein` | `LanglandsAssembly.HVRBernsteinGrowth` | `ATierableAxiomEndpoints.hvrBernsteinEndpoint` | Growth of stored variation/root-scale data; filter-family alignment required |
| `qqrh` | `LanglandsAssembly.QQRHIdentification` | `ATierableAxiomEndpoints.qqrhEndpoint` | Gives literal Mathlib RH using the supplied equivalence and all-slope field |

The Stage 1 cut also exposes `principalRawEstimate`, supplied by
`NativeArithmetic.principalRawCharacterEstimate`. It has the exact principal
raw-estimate arithmetic contract and is the one new authorized edge axiom.
Its justification is specialization of the historical full-AHVR conditional
provider under the standing full AHVR input. It is separate from weak sharp
AHVRPNT. See [NATIVE_WORKFLOW.md](NATIVE_WORKFLOW.md).

The selector also gives `rh_of_qqrh` as an explicit receiving implication
and `selectedRH` as its specialization to the existing axiom.
Neither is used as a shortcut to ζ3 irrationality.

## Full AHVR input for the stronger route

The actual historical type is `AHVR.ArithmeticHilbertVectorResolvent`.
It quantifies over primitive characters and supplies the actual
`CharacterWitness` with resolvent, trace, amplitude, determinant and ODE
identities. This is stronger and more concrete than the selected abstract
principal structure.

Its exact source signatures are retained in
[`../axioms/upstream/A-Tierable-Axioms.txt`](../axioms/upstream/A-Tierable-Axioms.txt),
sections 2–3, and the historical theorem is pinned to
[AHVRPrimeTruncatedImport.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean).

If a later cut needs the full witness itself, retain the exact definitions
needed to state it and select the authorized input in this shape:

```lean
axiom selectedFullAHVR : AHVR.ArithmeticHilbertVectorResolvent
```

That full-witness declaration remains a planned attachment. The first cut
instead selects the principal raw arithmetic output, so its provider proof
implementation need not be imported. No LCM bound, nonzero shrinking-form
family, or irrationality conclusion is introduced as a new axiom.

## Import choice

Use the copied sharp donor in the parent package, or the full Langlands sharp
module, but not both: they share namespace and declaration names.
The current selector chooses the copied donor and the local native arithmetic cut.

Do not import the broad `OddZetaConditional.SoftAxioms` module merely to
obtain the selected inputs: it includes unrelated research admissions.
The selector uses the two explicit donor modules and the registered native arithmetic cut.

## Source and native status

The selector has been statically reviewed. It has not been submitted to or
accepted by a native compiler in this work batch. The worker-08 request
covers only the original unconditional package.
