# Published MASTER_PACKAGE snapshot

This top-level folder is a publication mirror of `master-package` from source
commit `a6a68fbd2f57aafc42383a1cc455036f4e923fd4`.

The mathematical namespace and Lake package remain `MasterPackage`; this
folder name is only the repository publication path. The original
`master-package` directory remains canonical and unchanged.

Evidence boundary: source publication only. No Lean/Lake/kernel execution was
performed for this mirror, and no native work pass, final certification,
database admission, or theorem-binary publication is claimed.

---

# MASTER_PACKAGE — first theorem package

Branch: `main`  
Classification: **B-Tier soft / A-Tierable candidate source**  
Evidence: **prepared source only; not compiled in this submission**

This package implements the first formal dependency layer for the master
identity discussed across the AHVRPNT, GP/HVR/BKQR/Herglotz, Hardy--Littlewood,
TPC, and Goldbach programs.

## Master layer

`MasterPackage.Formulations` contains five equal-status propositions:

- `MASTER_FORMULATION_AHVR`
- `MASTER_FORMULATION_GP`
- `MASTER_FORMULATION_HVR`
- `MASTER_FORMULATION_BKQR`
- `MASTER_FORMULATION_HERGLOTZ`

`MasterEquivalenceAtlas` carries four adjacent equivalence ribs.  From any AHVR
realization the theorem `MASTER_PACKAGE_OF_AHVR` assembles all five, and the
package exposes `MASTER_PACKAGE_IFF_*` for each formulation.

## AX layer

`AXInputs` is copied from the existing
`LanglandsAssembly.ATierableAxiomEndpoints.AxiomEndpointBatch`.  Its fields are:

- `AX_QQRH`
- `AX_HVR_BERNSTEIN`
- `AX_HVR_RESOLVENT`
- `AX_PRINCIPAL_AHVR`
- `AX_PRINCIPAL_AHVRPNT`
- `AX_HXY`
- `AX_CAYLEY_CLOSURE`
- `AX_CAYLEY_STRUCTURAL`
- `AX_DIRICHLET_GRH_IDENTITIES`
- `AX_DEDEKIND_RH`

`REGISTERED_AX_INPUTS` is built from the existing registry.  No new axiom is
declared by this package.

Importantly, **Universal RH, sharp AHVRPNT, TPC, and Strong Goldbach are not AX
inputs**.

## WX layer

The first theorem deliberately keeps all new mathematical content visible:

1. `MasterCorrelationWorkInput.WX_AX_TO_MASTER_AHVR`
2. the `WX_*` sector maps in `SpecialisationWorkInputs`
3. the `WX_*` challenge bridges in `ChallengerWorkInputs`

A source or compiler pass cannot promote any of these to `AX_*`.

## Specialisations

The internal sector layer contains:

`ZERO_LINE`, `ONE_POINT`, `AFFINE_DIHEDRAL`, `AFFINE`,
`FIXED_SHIFT`, `PRIME_PAIRS`, `TWIN_PAIR`, `REFLECTION`, and
`GOLDBACH_REFLECTION`.

The intended arithmetic tree is

```text
MASTER_PACKAGE
  -> AFFINE_DIHEDRAL
       -> AFFINE -> FIXED_SHIFT -> PRIME_PAIRS -> TWIN_PAIR
       -> REFLECTION -> GOLDBACH_REFLECTION
  -> ZERO_LINE
  -> ONE_POINT
```

## Challengers

Four challengers reuse literal existing project predicates:

- Universal RH: `LanglandsAssembly.UNIVERSAL_RH_PLUS U`
- sharp AHVRPNT: `LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL`
- Twin Prime Conjecture: `AttackOnTPC.TwinPrimeConjecture`
- Strong Goldbach: `GoldbachConjecture.FiniteCore.StrongGoldbach`

Dickson and full fixed-shift Hardy--Littlewood are now literal arithmetic
predicates in `MasterPackage.ChallengerDefinitions`. Dickson quantifies over
finite admissible positive-slope affine systems; Hardy--Littlewood is the
normalized von-Mangoldt correlation limit with the explicit Euler-product
singular series. The stronger quantitative all-affine correlation law is also
recorded as `AffineHardyLittlewoodConjecture` for use as an internal sector.

## Capstone

```lean
MasterPackage.REGISTERED_AX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
```

states that the registered A-Tierable AX inputs, together with the explicit WX
correlation completion, sector maps, and challenger bridges, imply both the
five-formulation `MASTER_PACKAGE` and the six-challenger bundle.

This is a soft conditional theorem architecture. It does **not** assert any of
the WX providers, any challenger, final certification, database admission, or
published theorem binary.


## Reduced literal-arithmetic capstone

`MasterPackage.ArithmeticSpecialisations` now proves three internal reductions
rather than leaving them in the WX layer:

```text
AffineHardyLittlewood
  -> FixedShiftHardyLittlewood
  -> all fixed even pair laws
  -> twin-pair weighted law

GoldbachReflectionSector
  -> EventualStrongGoldbach
```

The second front door is

```lean
MasterPackage.REGISTERED_AX_REDUCED_MASTER_PACKAGE_DEFEATS_CHALLENGERS
```

Its unresolved challenger bridges are narrowed to:

- zero-line sector -> Universal RH;
- one-point sector -> sharp AHVRPNT;
- quantitative affine Hardy--Littlewood -> qualitative Dickson;
- weighted twin-pair law -> literal TPC;
- eventual Strong Goldbach -> all-range Strong Goldbach.

The affine-to-fixed-shift, fixed-shift-to-pair, pair-to-twin, and
Goldbach-reflection-to-eventual steps are no longer WX assumptions.


## Challenger theorem exits

The next reduction moves the arithmetic challenger arrows into proved source
theorems:

```text
AffineTailPrimeCountPositiveSector
  -> CHALLENGER_DICKSON

AffineHardyLittlewood
  -> CHALLENGER_HARDY_LITTLEWOOD

TwinGPTailSector
  -> CHALLENGER_TWIN_PRIME
     via the existing TPC_IFF_GP_TAIL_FLOOR

GoldbachAllRangeWeightedPositiveSector
  -> CHALLENGER_STRONG_GOLDBACH
     via the existing pair_of_weightedCount_pos
```

The new capstone is

```lean
MasterPackage.REGISTERED_AX_CHALLENGER_THEOREM_PACKAGE
```

Its challenger-side WX layer now contains only the zero-line -> Universal RH
and one-point -> sharp AHVRPNT identifications.  The remaining arithmetic work
has been moved to the master-to-specialisation sector inputs where it belongs.


## Fully theoremic Challenger exits

`MasterPackage.SpectralSpecialisations` uses existing project theorems to
remove the final Challenger-side work assumptions:

```text
UniversalCayleyZeroLoss
  -> UNIVERSAL_RH_PLUS
     via UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss

AHVRPNTATierToSharp.SharpLiftConditions
  -> AHVRPNT_UNCONDITIONAL
     via AHVRPNT_SHARP_OF_A_TIER_LIFT_CONDITIONS
```

Together with the arithmetic exits, the sharpest current source-level front
door is

```lean
MasterPackage.REGISTERED_AX_FULL_THEOREMIC_CHALLENGER_PACKAGE
```

All six Challenger arrows are theoremic in that front door. The remaining WX
content is exclusively the identification of the AHVR master formulation with
the six concrete specialisation sectors.  In particular, no Challenger is an
AX input and no Challenger-side implication is assumed.


## Canonical two-WX front door

The master architecture is now compressed to two unresolved inputs.

`AHVRMasterFormulation U REGISTERED_AX_INPUTS` is the concrete AHVR
correlation-completion face. It contains the six internal sector outputs
required for the theoremic Challenger exits, while its background is the exact
registered AX endpoint bundle.

`MasterEquivalenceWorkInput` contains only:

```text
WX_MASTER_EQUIVALENCE_ATLAS
```

which identifies that AHVR formulation with the GP, HVR, BKQR, and Herglotz
formulations.

The canonical capstone is:

```lean
MasterPackage.REGISTERED_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
```

Its logical form is

```text
REGISTERED AX ENDPOINTS
+ WX_MASTER_AHVR
+ WX_MASTER_EQUIVALENCE_ATLAS
--------------------------------
MASTER_PACKAGE
+ Universal RH
+ sharp AHVRPNT
+ Dickson
+ Hardy--Littlewood
+ Twin Primes
+ Strong Goldbach
```

No named Challenger is an AX or WX input to this capstone.


## Conditional formal closure

The first dedicated conditional closure is now:

```lean
MasterPackage.REGISTERED_AX_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
```

Its signature has exactly two unresolved work inputs:

```text
WX_MASTER_AHVR
WX_MASTER_EQUIVALENCE_ATLAS
```

and concludes:

```text
MASTER_PACKAGE ∧ CHALLENGERS
```

The AX side is fixed to `REGISTERED_AX_INPUTS`, which is copied from the
existing A-Tierable endpoint registry. No Challenger is an AX or WX premise.

The generic theorem
`MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED`
keeps the AX bundle explicit as an ordinary theorem argument. The registered
front door is a specialization of that generic theorem.

Evidence remains source-only until an explicitly assigned native E-worker
checks the exact module.


## Conditional formal closure V2

The first closure candidate was reported as failing, but no compiler diagnostic
lines were available in the chat. It is preserved unchanged.

V2 is deliberately isolated from the experimental arithmetic source tree:

```lean
SiegUndHeilConditional.REGISTERED_AX_MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE_V2
```

It imports only `LanglandsAssembly.ATierableAxiomEndpoints`.

Logical form:

```text
REGISTERED_AX_INPUTS
+ WXMasterCompletion
+ WXMasterAtlas
--------------------
MASTER_PACKAGE
+ CHALLENGERS
```

No Challenger inhabitant is an input. `WXMasterAtlas` contains equivalence and
specialization arrows only. This candidate is prepared but has not been
compiled.


## Standalone closure repair

The default Lake target has been changed from the experimental
`MasterPackage` library to the isolated:

```text
SiegUndHeilConditional
```

Root module:

```text
SiegUndHeilConditional.lean
```

It imports only `LanglandsAssembly.ATierableAxiomEndpoints`. The two failed
closure candidates remain preserved under `MasterPackage/` but are not part
of the default target dependency graph.

Canonical endpoint:

```lean
SiegUndHeilConditional.REGISTERED_AX_MASTER_PACKAGE_CONDITIONAL_FORMAL_CLOSURE
```

This repair is source-only until an assigned native E-worker checks it.

## Links — King-weighted Master merge

[KINGS_LINKS_MASTER_EQUIVALENCE](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/MASTER_MERGE.md) connects literal V39/V40 coordinates to a genuine compact moment carrier and a non-cancelling scalar error. [Generic weighted-loss receiver](MasterPackage/KingsLinksMasterMerge_uncompiled.lean) is prepared; no native verification or Challenger proof is claimed.
