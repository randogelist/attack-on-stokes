# Goldbach A-Tierable endpoint register

Classification: **hypothesized source reuse / soft A-Tier preparation only**.
The name A-Tierable is not a claim of proof or certification. Every imported
axiom retains its original scope. No StrongGoldbach inhabitant is admitted.

## Existing project inputs

All Stokes source references below are pinned to [96c00e2177e89b5e6464c32b3820f2a85596110b](https://github.com/randogelist/attack-on-stokes/tree/96c00e2177e89b5e6464c32b3820f2a85596110b/langlands-assembly/LanglandsAssembly).

| ID | Exact existing declaration | Use and limitation |
|---|---|---|
| A01 | `LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional` | Literal primitive-character sharp reconstruction of critical-line zero multiplicities. Standing hypothesis, not a proved all-zero or binary-correlation statement. |
| A02 | `LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT` | Abstract principal operator realization; a characterwise realization and identification remain separate. |
| A03 | `LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT` | Principal prime/zero reconstruction contract. Not automatically all characters. |
| A04 | `LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_HXY_ENDPOINT` | RH / H_XY / three function-space equivalences; no RH inhabitant supplied by that equivalence package. |
| A05 | `LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_CAYLEY_CLOSURE_ENDPOINT` | RH-equivalent Cayley criteria; structural tools only, no Goldbach positivity conclusion. |
| A06 | `LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT` | Existing identity atlas, not an unconditional GRH inhabitant. |
| A07 | `LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_HVR_RESOLVENT_ENDPOINT` | Positive HVR resolvent/moment contract. Optional spectral approach; an actual Goldbach-family identification is missing. |
| A08 | `LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_HVR_BERNSTEIN_ENDPOINT` | HVR growth contract, optional. No uniform prime-correlation claim. |

Source: [AHVRPNTSharpCutoffClosure.lean](https://github.com/randogelist/attack-on-stokes/blob/96c00e2177e89b5e6464c32b3820f2a85596110b/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean),
[ATierableAxiomEndpoints.lean](https://github.com/randogelist/attack-on-stokes/blob/96c00e2177e89b5e6464c32b3820f2a85596110b/langlands-assembly/LanglandsAssembly/ATierableAxiomEndpoints.lean),
[ATierHXY.lean](https://github.com/randogelist/attack-on-stokes/blob/96c00e2177e89b5e6464c32b3820f2a85596110b/langlands-assembly/LanglandsAssembly/ATierHXY.lean),
[ATierCayley.lean](https://github.com/randogelist/attack-on-stokes/blob/96c00e2177e89b5e6464c32b3820f2a85596110b/langlands-assembly/LanglandsAssembly/ATierCayley.lean),
[NativeEndpoints.lean](https://github.com/randogelist/attack-on-stokes/blob/96c00e2177e89b5e6464c32b3820f2a85596110b/langlands-assembly/LanglandsAssembly/NativeEndpoints.lean).

A01-A08 are available through typed aliases in ExistingEndpoints.lean; the
Goldbach receiving theorem does not claim to use them before a bridge is proved.

## New temporary finite-identity admission

A09: `GoldbachConjecture.Investigation.parityEnergyIdentity`.

For even N >= 4, with all Dirichlet characters modulo N, ordered weighted count
G(N), diagonal D(N) = log(N/2)^2 when N/2 is prime and zero otherwise:

    E_plus(N) - E_minus(N) = phi(N) * (G(N) - D(N)).

The source is [GOLDBACH_PARITY_ENERGY.md](https://github.com/randogelist/attack-on-goldbach/blob/acfc8dba3d56161dc6031d6d849550a944bdb3f7/PREPRINT_FORMALISATION/GOLDBACH_PARITY_ENERGY.md), a finite B-Tier derivation using orthogonality and the diagonal correction. We admit this literal identity temporarily for soft-A investigation; its own native proof remains outstanding. This does not admit strict positivity.

## Conditional arithmetic input (not a new unconditional axiom)

A10: `GoldbachConjecture.RawPrimeEstimate.AllPrimitiveRawCharacterEstimate`.
The historical theorem `AHVR.PrimeReconstruction.rawCharacterEstimate_of_importedFormula` takes
`hAHVR : ArithmeticHilbertVectorResolvent` and a primitive character.
Its output is the square-root/log-squared estimate for the actual centered
twisted von Mangoldt sum. L and C may depend on the character. The local
predicate copies that estimate and retains its all-primitive supply as an explicit
condition. Do not remove the historical AHVR premise or infer it from A01.

Pinned historical source:
[AHVRPrimeArithmetic](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeArithmetic.lean),
[AHVRPrimeMellin](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeMellin.lean),
[AHVRPrimeBoundary](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeBoundary.lean),
[AHVRPrimeTruncatedImport](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean).
A concrete transport from the historical AHVR package is not yet implemented.

## Further reusable B-Tier sources (not admitted positivity axioms)

- [Arithmetic identities](https://github.com/randogelist/attack-on-goldbach/blob/acfc8dba3d56161dc6031d6d849550a944bdb3f7/PREPRINT_FORMALISATION/ARITHMETIC_IDENTITIES.md):
  primitive-conductor expansion, Mobius divisor expansion with prime-power subtraction,
  and cube-root sieve with semiprime correction.
- [Paired-Jacobsthal propagation](https://github.com/randogelist/attack-on-goldbach/blob/acfc8dba3d56161dc6031d6d849550a944bdb3f7/PREPRINT_FORMALISATION/PAIRED_JACOBSTHAL_RESERVE_PROPAGATION_B.txt):
  reported reserve base at p=97, open uniform propagation, first open transition
  97 to 101. Neither the finite record nor universal propagation is admitted here.
- Finite Goldbach verification through 4*10^18:
  [published computational result](https://sweet.ua.pt/tos/bib/4.12.html).
  The finite-base predicate is explicit; no native certificate imported.

## Missing bridge and target

Define the parity gap as E_plus + phi(N) D(N) - E_minus.
Investigate a uniform lower bound for this actual quantity on all sufficiently
large even N, for example gap >= c * phi(N) * N with c > 0.
The bound is a proposed sufficient analytic condition, not an established
equivalence or a new axiom. The finite base must overlap the threshold.
Individual character estimates alone do not control the signed second moment
at the needed precision. A01 reconstructs only critical-line zeros.

The final target is the literal StrongGoldbach predicate.
No StrongGoldbach axiom, arbitrary positivity axiom, or hidden target witness
is introduced. No evidence promotion follows from this register.
