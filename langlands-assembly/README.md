# Langlands Assembly

Branch: `langlands-angle`

This package is a compiler-facing B-Tier hypothesis assembly for the frozen
endpoint `LANGLANDS_COMPLETION`. It mirrors the conclusion shapes of five
project-native endpoints without importing their large historical source
closures.

## Five native contracts

1. `QQRHIdentification`
   - all-slope QQRH;
   - cofinal-slope QQRH;
   - all-slope angular positivity;
   - the three RH equivalence interfaces.
2. `HVRBernsteinGrowth`
   - convergence of the actual root-scale sequence to the spectral radius;
   - exact unit variation in every row.
3. `HVRPositiveResolvent`
   - one probability measure supported on `[0,1]`;
   - exact normalized moments;
   - germ and upper-half-plane resolvent identification.
4. `PrincipalAHVR`
   - self-adjoint operator contract;
   - exact spectral/zero measure identity;
   - summable reference trace, determinant identity, and scalar ODE.
5. `PrincipalAHVRPNT`
   - premise-free principal prime-power reconstruction against every compactly
     supported continuous real test function.

`NativeEndpointBatch` bundles these five objects. The core interface module
`HypothesizedBatch.lean` remains parameterized by `StandingNativeHypotheses`.
The aggregate test target additionally imports `HypothesizedObjects.lean`,
which declares exactly five visible axioms and assembles them into
`Hypothesized.nativeEndpointBatch`. This is intentional hypothesis-mode source,
not unconditional theorem evidence.

The axiom-backed batch is checked by `HypothesizedAudit.lean`. Its audit prints
the axiom dependencies of
`Hypothesized.HYPOTHESIZED_NATIVE_ENDPOINT_BATCH`, so a successful native build
cannot be mistaken for an axiom-free proof.

## Frozen Langlands completion trilogy

- `LANGLANDS_COMPLETION_I`: self-adjoint construction and prime-power
  reconstruction for every datum.
- `LANGLANDS_COMPLETION_II`: exact zero identification, completeness,
  multiplicity preservation, and absence of extraneous spectrum.
- `LANGLANDS_COMPLETION_III`: `LANGLANDS_COMPLETION` implies `GRAND_RH_PLUS`.

The principal conditional root is

```lean
QQRH_HVR_AHVR_AHVRPNT_TO_LANGLANDS_COMPLETION
```

It consumes an `AssemblyInput`. The field `NativeToLanglandsLift` remains the
explicit open mathematical generalization from the five conductor-one/native
objects to all admissible Langlands data. The test target does not hypothesize
or construct that lift.

## Package target

```text
repository: randogelist/attack-on-stokes
branch: langlands-angle
package: langlands-assembly
target: LanglandsAssembly
toolchain: leanprover/lean4:v4.33.0
mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
```

The intended native command is `lake build LanglandsAssembly` from this folder.
No Lean, Lake, kernel audit, or hashing is authorized in the assistant
workspace. A successful native work check establishes only that this explicit
hypothesis-mode package elaborates at its exact source revision; it is not final
certification, database admission, proof of the five hypotheses, or proof of
`LANGLANDS_COMPLETION`.
