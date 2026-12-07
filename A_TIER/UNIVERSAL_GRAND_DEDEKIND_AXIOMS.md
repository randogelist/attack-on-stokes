# Extended A-Tierable axiom atlas — Universal, Grand, and Dedekind layers

**Branch:** `main`  
**Classification:** `STATIC_SOURCE_REGISTER / AXIOM_DEPENDENCY_ADDENDUM`  
**Source baseline inspected:** `1189e4cc0b7485224eb6584053236fec7cd247ac`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** source identification only. No Lean/Lake/kernel run, native work pass, final certification, database admission, or theorem-binary publication is claimed.

This file extends the central [`A-TIERABLE-AXIOMS.md`](../A-TIERABLE-AXIOMS.md)
register through the noncentral, target-backed, and design-stage axiom packages
that create the strongest selected-family RH/Grand-RH/Dedekind consequences in
the repository.

The central `AxiomEndpointBatch` deliberately excludes `GRAND_RH_PLUS`, sharp
AHVRPNT, Universal RH, and the cross-family bridges. Those exclusions are
correct for the canonical master-package AX surface. They do **not** mean that
no other module in the repository declares these objects or bridge packages as
visible axioms. This addendum records those additional layers explicitly.

---

## 1. Extended visible axiom inventory

| ID | Exact declaration | Exact role | Classification and limitation |
|---|---|---|---|
| `AX19` | `LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional` | Inhabits `AHVRPNT_UNCONDITIONAL`: premise-free sharp reconstruction for every primitive Dirichlet character and compactly supported test. | `AX-LIVE`, outside the central batch. The historical theorem had a full AHVR premise. Fixed-test convergence does not supply moving-test or mixed additive-phase uniformity. |
| `AX20` | `LanglandsAssembly.Hypothesized.grandRHPlusPackage` | Selects one `LanglandsFamily` and directly supplies `GRAND_RH_PLUS` for it. | `TARGET-BACKED AX-LIVE`. This is intentionally excluded from the canonical A-Tierable batch because it inhabits a terminal target. |
| `AX21` | `LanglandsAssembly.Hypothesized.grandRHPlusRiemannSpecialization` | Supplies `GRAND_RH_PLUS F → RiemannHypothesis` for the same selected family. | `BRIDGE AX-LIVE`. One-way only; it is not an RH-to-Grand-RH lift. |
| `AX22` | `LanglandsAssembly.Hypothesized.principalEndpointCompatibility` | Identifies the selected principal datum with the registered AHVR/AHVRPNT endpoint batch. | `OBJECT-IDENTIFICATION AX-LIVE`. It is load-bearing for top-down endpoint connections and must preserve every normalization. |
| `AX23` | `LanglandsAssembly.Hypothesized.dedekindGrandRHBridgePackage` | Supplies a positive Dedekind-Cayley reduction and an exact Dedekind subfamily embedding for the selected Dedekind and Langlands families. | `BRIDGE AX-LIVE`. It is the entire nontrivial selected Dedekind↔Grand cross-family transport package. |
| `AX24` | `LanglandsAssembly.Hypothesized.aTierableUniversalGrandEndpointPackage` | Selects a universal completed-L family and supplies the exact Universal↔Grand Cayley bridge to the already selected Langlands family. | `A-TIERABLE BRIDGE AX-LIVE`. It does not declare Universal RH directly, but together with structural identities it yields Universal-RH-plus ↔ Grand-RH-plus. |
| `AX25` | `LanglandsAssembly.PotentiallyATierableGrandRHClosure.potentiallyATierableConditions` | Selects Dedekind and Langlands families and supplies a positive Dedekind-Cayley reduction. | `DESIGN-STAGE AX-LIVE`. Dedekind RH remains the sole proposition premise of the resulting conditional closure. |
| `AX26` | `LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableUniversalForwardExtension` | Selects a universal family and supplies Grand-to-Universal Cayley transport. | `DESIGN-STAGE AX-LIVE`. Sufficient for the forward implication `Dedekind RH → Grand RH-plus → Universal RH-plus`; no reverse embedding is included. |
| `AX27` | `LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableReverseEquivalenceExtension` | Supplies the Dedekind and Grand subfamily embeddings needed for the reverse directions. | `DESIGN-STAGE AX-LIVE`. Used only to upgrade the forward closure to the full six-node equivalence chain. |

These nine declarations are **not** additional fields of
`ATierableAxiomEndpoints.AxiomEndpointBatch`. They form separate dependency
layers with materially different logical status.

---

## 2. Exact six-node Universal–Grand–Dedekind identity

The strongest selected cross-family identity is represented by

```lean
LanglandsAssembly.UniversalGrandDedekindFullEquivalenceChain
```

with the six nodes

```text
UNIVERSAL_RH_PLUS U
  ↔ UniversalCayleyZeroLoss A U
  ↔ FamilyCayleyZeroLoss A F
  ↔ GRAND_RH_PLUS F
  ↔ DedekindCayleyZeroLoss A K
  ↔ DEDEKIND_RH K.
```

The generic constructor is

```lean
FULL_UNIVERSAL_GRAND_DEDEKIND_EQUIVALENCE_CHAIN_OF_CAYLEY_BRIDGES.
```

It consumes exactly two reduced cross-family Cayley bridges:

```text
UniversalGrandRHCayleyBridge A U F
DedekindGrandRHCayleyBridge A K F.
```

Everything else in the six-node chain is structural projection and composition.
The constructor is an `ID-CLOSED` theorem relative to those two bridge objects;
it does not manufacture either bridge.

Derived generic composites are

```lean
UniversalGrandDedekindFullEquivalenceChain.universalRHPlus_iff_grandRHPlus
UniversalGrandDedekindFullEquivalenceChain.grandRHPlus_iff_dedekindRH
UniversalGrandDedekindFullEquivalenceChain.universalRHPlus_iff_dedekindRH
UniversalGrandDedekindFullEquivalenceChain.adjacentComponents
UniversalGrandDedekindFullEquivalenceChain.threeNodeComponents.
```

---

## 3. Selected axiom-backed six-node package

The selected source package combines:

```text
ATierGrandRHStructural.cayleyAxiomEndpointPackage
Hypothesized.aTierableUniversalGrandEndpointPackage
ATierableAxiomEndpoints.dedekindRHEndpointPackage
Hypothesized.dedekindGrandRHBridgePackage.
```

Its exact named roots are

```lean
Hypothesized.A_TIERABLE_UNIVERSAL_GRAND_RH_CAYLEY_BRIDGE
Hypothesized.HYPOTHESIZED_DEDEKIND_GRAND_RH_CAYLEY_BRIDGE
Hypothesized.B_TIER_FULL_UNIVERSAL_GRAND_DEDEKIND_EQUIVALENCE_CHAIN
Hypothesized.B_TIER_UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH
Hypothesized.B_TIER_UNIVERSAL_GRAND_DEDEKIND_THREE_NODE_EQUIVALENCE
Hypothesized.B_TIER_FULL_UNIVERSAL_GRAND_DEDEKIND_CAYLEY_COMPONENTS.
```

The selected Dedekind endpoint is already inhabited in the central batch.
Consequently the selected bridge packages yield the explicit theorem

```lean
Hypothesized.HYPOTHESIZED_UNIVERSAL_RH_PLUS_FROM_DEDEKIND_ENDPOINT.
```

This is one of the strongest direct theorem inhabitants in the repository. Its
correct reading is:

```text
registered selected-family Dedekind-RH axiom
+ registered structural Cayley axiom
+ Universal↔Grand bridge axiom
+ Grand↔Dedekind bridge axiom
----------------------------------------------
Universal-RH-plus for the selected universal family.
```

It is not an unconditional proof of Universal RH. Its dependency chain is the
mathematical content that must be recovered or replaced.

The corresponding selected Grand/Dedekind roots are

```lean
Hypothesized.HYPOTHESIZED_DEDEKIND_ENDPOINT_TO_GRAND_RH_PLUS
Hypothesized.HYPOTHESIZED_GRAND_RH_PLUS_IFF_DEDEKIND_RH
Hypothesized.HYPOTHESIZED_FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN
Hypothesized.HYPOTHESIZED_DEDEKIND_GRAND_RH_TO_RIEMANN_REDUCTION_CHAIN.
```

The last chain terminates in a genuine one-way projection to literal
`RiemannHypothesis`. A reverse `RiemannToDedekindLift` or full
`DedekindRiemannEquivalence` is still an additional assertion.

---

## 4. Minimal forward closure versus full equivalence

The potentially A-Tierable source deliberately separates the two strengths.

### 4.1 Minimal forward conditions

```text
positive Dedekind Cayley reduction
+ Grand-to-Universal Cayley transport
------------------------------------
DEDEKIND_RH K → GRAND_RH_PLUS F → UNIVERSAL_RH_PLUS U.
```

Exact theorem roots:

```lean
PotentiallyATierableUniversalClosure.UNIVERSAL_RH_PLUS_CONDITIONAL_FORMAL_CLOSURE
PotentiallyATierableUniversalClosure.FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE
PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_CONDITIONAL_FORMAL_CLOSURE
PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_FULL_THREE_NODE_CLOSURE.
```

This forward package does not store RH, Grand RH-plus, Universal RH-plus, or any
reverse embedding as a field.

### 4.2 Full-equivalence extension

The reverse extension adds

```text
DedekindSubfamilyEmbedding K F
GrandSubfamilyEmbedding F U.
```

Together with the two forward transports, these produce

```lean
PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN
PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE.
```

This distinction is essential: the conditional implication requires two
forward constructions, whereas the six-node equivalence requires four directed
constructions.

---

## 5. Separate target-backed historical layer

`HypothesizedObjects.lean` also retains an older top-down package:

```text
grandRHPlusPackage
+ grandRHPlusRiemannSpecialization
+ principalEndpointCompatibility.
```

That layer directly assumes selected-family `GRAND_RH_PLUS` and then connects
it to literal RH and the principal endpoint batch. It is useful for dependency
and transport tests, but it is not a suitable AX basis for a proof whose target
is Grand RH-plus.

The canonical master package correctly avoids this circularity by using only
`ATierableAxiomEndpoints.AxiomEndpointBatch` and keeping Universal RH, sharp
AHVRPNT, Dickson, Hardy–Littlewood, Twin Primes, and Strong Goldbach as
conclusions.

---

## 6. Federated local axiom groups

The following strong local admissions are deliberately outside the central
Langlands batch.

### 6.1 Twin-prime fixed-anchor package

```lean
AttackOnTPC.AxiomaticFixedAnchor.AX01_CRITICAL_ANCHOR_SUMMABILITY
AttackOnTPC.AxiomaticFixedAnchor.AX02_FIXED_ANCHOR_WINDOW_MATCH
AttackOnTPC.AxiomaticFixedAnchor.AX03_COFINAL_SHIFTED_SPECTRAL_PAIRS.
```

Together with `ahvrpntUnconditional`, the selected conditional theorem derives
`GPTailFloor`, `GGHTailSaturation`, and `TwinPrimeConjecture`. The third axiom is
already TPC-equivalent under the anchor match; the resulting `AXIOMATIC_TPC` is
therefore a conditional work-check theorem, not an unconditional proof.

### 6.2 Twin-prime Weil package

```lean
AttackOnTPC.WeilShifted.Admitted.AX_WEIL_ZERO_KERNEL_SUMMABILITY
AttackOnTPC.WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA
AttackOnTPC.WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN.
```

These supply the independent Weil-readout and shifted-margin route. The final
margin is the TPC-strength frontier; Universal RH alone does not supply it.

### 6.3 Goldbach finite identity

```lean
GoldbachConjecture.Investigation.parityEnergyIdentity :
  GoldbachConjecture.FiniteCore.ParityEnergyIdentity.
```

This is a temporary finite-identity admission, not a positivity axiom. The
remaining load-bearing input is a uniform positive lower bound for the actual
parity gap plus an overlapping finite base.

### 6.4 Yang–Mills lateral obstruction experiment

```lean
AttackOnYM.AX_NSE_B_T3_OBSTRUCTION : ¬ NSE_B_T3.
```

This is explicitly a package-local research axiom. It is not a proved NSE
counterexample and does not by itself assert any Yang–Mills mass-gap result.
It must never be merged into the central A-Tierable number-theory or MMSM AX
surface.

---

## 7. Replacement order

A non-circular recovery program should replace the strongest bridge packages in
this order:

1. construct the positive Dedekind Cayley reduction for exact named families;
2. construct the Dedekind subfamily embedding independently;
3. construct Grand-to-Universal Cayley transport;
4. construct the Grand subfamily embedding independently;
5. replace the selected Dedekind-RH inhabitant or restrict it to a genuinely established family;
6. recover the structural Cayley identity package from its historical source;
7. replace premise-free sharp AHVRPNT by the exact historical theorem or a new proof;
8. only then promote any selected six-node consequence beyond conditional source status.

Removing only the final target-backed `grandRHPlusPackage` is insufficient:
the selected Universal/Grand/Dedekind theorem still depends on the bridge and
Dedekind endpoint axioms listed above.

---

## 8. Evidence boundary

This addendum is a static dependency register. It does not alter any Lean
source, theorem type, project goal, provider pin, or evidence stage. No worker
was assigned. A future native audit must bind the exact source commit, package,
target, and E-backed WSL Leaner worker. A native work pass would still remain
distinct from final certification, database admission, and authorized
publication.