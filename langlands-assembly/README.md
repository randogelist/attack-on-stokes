# Langlands Assembly

Branch: `langlands-angle`

This package now keeps two evidence layers separate.

## A-Tier external theorem layer

`LanglandsAssembly.ATierHXY` is a lightweight adapter for the frozen FIX6
package in `randogelist/Methlib` under `REEMANIANS/BanachExt`.
Its exact source root is

```lean
HXY_THREE_FUNCTION_SPACE_EQUIVALENCES :
  (∀ X Y : ℕ, HXYThreeSpaces.HXY X Y ↔ RiemannHypothesis) ∧
  (RiemannHypothesis ↔ HXYThreeSpaces.BanachExt) ∧
  (RiemannHypothesis ↔ HXYThreeSpaces.HilbertRep) ∧
  (RiemannHypothesis ↔ HXYThreeSpaces.HolExt)
```

The source defines

```lean
HXY X Y := CancellationBudget.Admissible ⟨X, Y⟩
```

and the adapter defines `H00 := HXY 0 0`. Therefore the zero-budget theorem is
derived from the universal endpoint rather than introduced as a separate input.

The proposition symbols and root theorem are visible external declarations
because this compact package does not import the large historical closure.
`ATierHXYAudit.lean` prints the dependency of the root and all derived
specializations. The source package records FIX6 native PASS, exact-type PASS,
and a standard-only theorem-level axiom audit. This newly extended branch
revision has not yet received its own native work check.

## B-Tier hypothesis assembly

The existing compiler-facing B-Tier layer targets `LANGLANDS_COMPLETION`. It
mirrors the conclusion shapes of five project-native endpoints without
importing their historical source closures:

1. `QQRHIdentification`;
2. `HVRBernsteinGrowth`;
3. `HVRPositiveResolvent`;
4. `PrincipalAHVR`;
5. `PrincipalAHVRPNT`.

`NativeEndpointBatch` bundles these objects. `HypothesizedObjects.lean` declares
five visible axioms and assembles them into
`Hypothesized.nativeEndpointBatch`. This remains intentional hypothesis-mode
source and is not promoted by the A-Tier H_XY adapter.

`HypothesizedAudit.lean` prints the dependency of
`Hypothesized.HYPOTHESIZED_NATIVE_ENDPOINT_BATCH`, so a successful build cannot
hide the five hypotheses.

## Conditional Langlands completion

The principal conditional root is

```lean
QQRH_HVR_AHVR_AHVRPNT_TO_LANGLANDS_COMPLETION
```

It consumes an `AssemblyInput`. `NativeToLanglandsLift` remains the explicit
open generalization from the five native objects to all admissible Langlands
data. The test target neither hypothesizes nor constructs that lift.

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
workspace. A native work pass checks the exact submitted source revision; it is
not final certification, database admission, a fresh proof of the external
A-Tier source theorem, proof of the five B-Tier hypotheses, or proof of
`LANGLANDS_COMPLETION`.
