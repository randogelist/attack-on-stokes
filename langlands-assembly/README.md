# Langlands Assembly

Branch: `langlands-angle`

This package keeps copied A-Tierable theorem inputs, B-Tier transfer bridges,
and the `GRAND_RH_PLUS` target visibly separate.

## Copied A-Tierable axiom endpoint layer

`LanglandsAssembly.ATierableAxiomEndpoints` is the project-facing registry for
the exact endpoint interfaces currently admitted as visible axioms:

1. `QQRHEndpoint := QQRHIdentification`;
2. `HVRBernsteinEndpoint := HVRBernsteinGrowth`;
3. `HVRResolventEndpoint := HVRPositiveResolvent`;
4. `PrincipalAHVREndpoint := PrincipalAHVR`;
5. `PrincipalAHVRPNTEndpoint := PrincipalAHVRPNT`;
6. `HXYEndpointPackage`;
7. `CayleyClosureEndpointPackage`;
8. `CayleyStructuralEndpointPackage`;
9. `DirichletGRHIdentityEndpoint`;
10. `DedekindRHEndpoint` for one selected Dedekind family.

They are assembled into

```lean
ATierableAxiomEndpoints.AxiomEndpointBatch
```

with witness

```lean
ATierableAxiomEndpoints.A_TIERABLE_AXIOM_ENDPOINT_BATCH
```

`GRAND_RH_PLUS`, an inhabitant of the RH-to-GRH frontier, and every
Dedekind-to-Langlands reduction are deliberately absent from this batch. The
registry therefore contains inputs and identity adapters only and cannot close
the target by assumption. `A-Tierable` is classification metadata, not a claim
that this lightweight package has recompiled each historical proof tree. The
audits print every dependency separately.

`HypothesizedObjects` preserves the old public names but now projects them from
this copied registry rather than declaring a second set of endpoint axioms.

## Dirichlet-GRH identity atlas

`ATierableDirichletGRHIdentities` records the proposition-level identities
already isolated across the project sources. Its closed layer contains:

```text
primitive Dirichlet GRH
  ↔ textbook all-character Dirichlet GRH
  ↔ DirichletLZerosOnLine
  ↔ FiniteDirichletFactorizationGRH
```

and the equivalent generalized Cayley and completed-pair formulations:

```text
generalized Cayley zero loss
  ↔ generalized Cayley saturation
  ↔ generalized Cayley unit-energy preservation
  ↔ completed-pair slit-theta zero-freeness
  ↔ completed-pair logarithmic-derivative totality
  ↔ completed-pair actual-Cayley totality
  ↔ primitive Dirichlet GRH.
```

The open RH-to-GRH implication is not assumed. Instead, the identity package
records that each of the following is an equivalent presentation of that same
frontier:

```text
generalized Cayley lift
a GolPhi-to-generalized cross-Cayley transfer
a zeta-to-generalized cross-Cayley transfer
first completed-L-factor nonvanishing
four completed-L-factor nonvanishing
RH → primitive Dirichlet GRH
```

The HVR layer additionally records relative completed-packet propagation iff
global propagation. Its route to the generalized Cayley lift keeps the divisor
decomposition, conductor-one RH readout, primitive-packet GRH readout, and
relative-propagation premise explicit.

`DirichletDedekindGrandRHChain` packages the complete candidate route:

```text
RiemannHypothesis
  ↔ primitive Dirichlet GRH
  ↔ textbook Dirichlet GRH
  ↔ finite Dirichlet-factorization GRH
  ↔ cyclotomic Dedekind RH
  ↔ abelian-over-Q Dedekind RH
  ↔ selected all-field Dedekind RH
  ↔ GRAND_RH_PLUS.
```

Its proposition-level object is

```lean
RHDirichletDedekindGrandFullEquivalenceChain A D K F
```

and the principal constructor is

```lean
FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN
```

The constructor requires an inhabitant of the RH-to-GRH frontier, a
`DirichletDedekindBridgePackage`, and the existing Dedekind/Grand equivalence
chain. Alternative constructors accept the GolPhi transfer, zeta transfer,
first-factor condition, four-factor condition, or synchronized HVR propagation.

The three Dedekind-facing identities are intentionally *not* included in the
A-Tierable identity package. They remain explicit B-Tier obligations:

```text
finite factorization ↔ cyclotomic Dedekind RH
cyclotomic Dedekind RH ↔ abelian-over-Q Dedekind RH
abelian-over-Q Dedekind RH ↔ selected all-field Dedekind RH.
```

## Compact tests for the sharp cutoff

The [B-Tier compact-test paper](../DAI/AHVRPNT_Compact_Tests.md) uses the [prime statistic and reconstruction target](LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L77-L97). For a fixed primitive character, it gives the zero-displacement exponent for any nonzero nonnegative continuous compact test and describes cancellation for signed tests. It leaves the boundedness estimate open and supplies no new Lean evidence.

## H_XY external theorem layer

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

## Cayley packages

`ATierCayley` records the four RH-equivalent Cayley closure predicates.
`ATierGrandRHStructural` supplies the pointwise Cayley and angular identities
used to rewrite both `GRAND_RH_PLUS` and `DEDEKIND_RH` as zero-defect
statements. The latter is represented by the named visible package

```lean
ATierGrandRHStructural.CayleyAxiomEndpointPackage
```

and the copied registry carries that same package rather than introducing a
duplicate Cayley axiom.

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

`DedekindGrandRHFullChain` packages the complete four-node chain:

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
reverse endpoint orientation.

Three conditional forward routes are exposed:

1. `PositiveDedekindCayleyReduction`: every family-zero defect is nonnegative
   and dominated by a genuine Dedekind-zero defect;
2. `DedekindRealPartZeroCover`: every family zero has the real part of a
   genuine Dedekind zero, with `DedekindExactZeroCover` as a stronger variant;
3. `FinitePositiveDedekindCayleyDecomposition`: every family-zero defect is a
   finite positive linear combination of genuine Dedekind-zero defects.

Each route factors through `DedekindCayleyTransport`. Together with the exact
`DedekindSubfamilyEmbedding`, each yields the entire four-node equivalence chain.
None of these bridge inhabitants is supplied by the A-Tierable axiom registry.

## Chain down to literal RH

`DedekindGrandRHRiemannChain` separates the valid one-way reduction from the
stronger five-node equivalence.

The existing same-family `GrandRHPlusRiemannSpecialization` yields

```text
DEDEKIND_RH K
  ↔ DedekindCayleyZeroLoss A K
  ↔ FamilyCayleyZeroLoss A F
  ↔ GRAND_RH_PLUS F
  → RiemannHypothesis
```

as the proposition-level object

```lean
DedekindGrandRHRiemannReductionChain A K F
```

The selected Dedekind bridge now uses the exact Langlands family already carried
by `grandRHPlusPackage`; therefore the registered Riemann specialization really
appends the final arrow to that selected chain. The selected theorem is

```lean
HYPOTHESIZED_DEDEKIND_GRAND_RH_TO_RIEMANN_REDUCTION_CHAIN
```

A genuine fifth equivalence node requires the additional bridge

```lean
DedekindRiemannEquivalence K :
  DEDEKIND_RH K ↔ RiemannHypothesis
```

or, equivalently, both

```lean
DedekindRiemannProjection K
RiemannToDedekindLift K
```

Once this is supplied, the full object is

```lean
DedekindGrandRHRiemannFullEquivalenceChain A K F
```

and records

```text
DEDEKIND_RH K
  ↔ DedekindCayleyZeroLoss A K
  ↔ FamilyCayleyZeroLoss A F
  ↔ GRAND_RH_PLUS F
  ↔ RiemannHypothesis
  ↔ HXY X Y
```

for every fixed pair `X Y`.

For a singleton Dedekind family consisting only of the rational field, the
Dedekind/Riemann equivalence should come from exact identification of its zeta
datum with the Riemann zeta datum. For a family containing all number fields,
the reverse `RiemannToDedekindLift` is a substantive additional assertion; the
source does not silently infer universal Dedekind RH from ordinary RH.

The selected B-Tier package exposes:

```lean
HYPOTHESIZED_DEDEKIND_GRAND_RH_CAYLEY_BRIDGE
HYPOTHESIZED_FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN
HYPOTHESIZED_FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_COMPONENTS
HYPOTHESIZED_DEDEKIND_GRAND_RH_TO_RIEMANN_REDUCTION_CHAIN
HYPOTHESIZED_DEDEKIND_GRAND_RH_TO_RIEMANN_REDUCTION_COMPONENTS
HYPOTHESIZED_GRAND_RH_PLUS_IFF_DEDEKIND_RH
```

The endpoint equivalence is derived from the four-node chain. The RH projection
is derived from the same chain plus the registered same-family specialization.
None of the cover, decomposition, transport, reverse RH lift, RH, or GrandRH
statements is proved unconditionally by this source organization.

## Separate B-Tier target layer

For historical top-down tests, `HypothesizedObjects` still contains a separate

```lean
GrandRHPlusPackage
```

and explicit compatibility bridges. This object is not part of
`ATierableAxiomEndpoints.AxiomEndpointBatch`; its audit remains separate so it
cannot be mistaken for an input to a Soft-A conditional proof.

The Dedekind bridge reuses that already registered GrandRH-plus family rather
than selecting a second abstract Langlands family. This alignment is what makes
the selected one-way reduction to literal RH well-typed.

## Conditional Langlands completion

The principal conditional root is

```lean
QQRH_HVR_AHVR_AHVRPNT_TO_LANGLANDS_COMPLETION
```

It consumes an `AssemblyInput`. `NativeToLanglandsLift` remains the explicit
open generalization from the five historical native objects to all admissible
Langlands data. The test target neither hypothesizes nor constructs that lift.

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
not final certification, database admission, proof of the copied A-Tierable
source theorems, proof of the RH-to-GRH frontier, proof of the B-Tier Dedekind
bridges, or proof of `LANGLANDS_COMPLETION`.

## PLSI global/local top-level skeleton

See [PLSI_TOP_LEVEL.md](PLSI_TOP_LEVEL.md) and [plsi-top-level.json](plsi-top-level.json). The conditional PLSI module reuses the exact repaired core and connects the existing Grand/Universal families to finite Satake data. New native work evidence is required.

## PLSI axiomatic master extension

See [PLSI_AXIOMATIC_MASTER.md](PLSI_AXIOMATIC_MASTER.md) and [plsi-axiomatic-master.json](plsi-axiomatic-master.json). The new receiving module uses explicit HVR transport, AHVRPNT exhaustion and prime-Laguerre alignment conditions; native work evidence remains pending.
