# Langlands Assembly

Branch: `langlands-angle`

This package keeps A-Tier external identities and B-Tier conditional bridge
objects visibly separate.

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

`ATierGrandRHStructural` supplies the pointwise Cayley and angular identities
used to rewrite both `GRAND_RH_PLUS` and `DEDEKIND_RH` as zero-defect
statements. The external dependencies remain visible in the audit modules.

## Full Dedekind--GrandRH equivalence chain

The exact reduced middle node is

```lean
FamilyCayleyZeroLoss A F ↔ DedekindCayleyZeroLoss A K
```

and the strengthening module proves

```lean
(GRAND_RH_PLUS F ↔ DEDEKIND_RH K) ↔
  DedekindGrandRHCayleyBridge A K F
```

`DedekindGrandRHFullChain` now packages the complete four-node chain:

```text
DEDEKIND_RH K
  ↔ DedekindCayleyZeroLoss A K
  ↔ FamilyCayleyZeroLoss A F
  ↔ GRAND_RH_PLUS F
```

The proposition-level object is

```lean
DedekindGrandRHFullEquivalenceChain A K F
```

and records the three adjacent equivalences separately. Its derived theorems
compose the first two links, the final two links, all three links, and the
reverse endpoint orientation. The theorem

```lean
DedekindGrandRHFullEquivalenceChain.components
```

exposes the three adjacent equivalences and the total
`DEDEKIND_RH K ↔ GRAND_RH_PLUS F` composite simultaneously.

Three conditional forward routes are exposed:

1. `PositiveDedekindCayleyReduction`: every family-zero defect is nonnegative
   and dominated by a genuine Dedekind-zero defect;
2. `DedekindRealPartZeroCover`: every family zero has the real part of a
   genuine Dedekind zero, with `DedekindExactZeroCover` as a stronger variant;
3. `FinitePositiveDedekindCayleyDecomposition`: every family-zero defect is a
   finite positive linear combination of genuine Dedekind-zero defects.

Each route factors through `DedekindCayleyTransport`. Together with the exact
`DedekindSubfamilyEmbedding`, each now yields the entire four-node equivalence
chain rather than only the endpoint equivalence.

The selected B-Tier package exposes:

```lean
HYPOTHESIZED_DEDEKIND_GRAND_RH_CAYLEY_BRIDGE
HYPOTHESIZED_FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN
HYPOTHESIZED_FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_COMPONENTS
HYPOTHESIZED_GRAND_RH_PLUS_IFF_DEDEKIND_RH
```

The final endpoint theorem is derived from the full chain. None of the cover,
decomposition, transport, RH, or GrandRH statements is proved unconditionally
by this source organization.

## B-Tier hypothesis assembly

The compiler-facing B-Tier layer also targets `LANGLANDS_COMPLETION`. It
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

`HypothesizedObjects.lean` also registers one selected abstract Dedekind family
and a visible `DEDEKIND_RH` endpoint hypothesis. The bridge package reuses that
exact family instead of silently selecting a second Dedekind family.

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
A-Tier source theorem, proof of the B-Tier bridge hypotheses, or proof of
`LANGLANDS_COMPLETION`.
