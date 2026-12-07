# A-Tierable axiom-elimination roadmap

**Branch:** `main`  
**Classification:** `STATIC_PROOF_RECOVERY_PLAN`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** planning and source classification only. No Lean/Lake/kernel run, worker request, final certification, database admission, or theorem-binary publication is claimed.

This roadmap converts the project-wide axiom and identity atlas into a proof-
recovery order. It does not propose deleting declarations merely to reduce an
axiom count. The objective is to replace each visible research axiom or open
work package by an exact construction while preserving theorem statements,
normalizations, selected families, and evidence boundaries.

The central references are:

- [`../A-TIERABLE-AXIOMS.md`](../A-TIERABLE-AXIOMS.md),
- [`UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md`](UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md),
- [`A_TIERABLE_AXIOM_IDENTITY_ATLAS.json`](A_TIERABLE_AXIOM_IDENTITY_ATLAS.json),
- [`../sieg-und-heil/MasterPackage/ATierableGlobalAudit.lean`](../sieg-und-heil/MasterPackage/ATierableGlobalAudit.lean),
- [`../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/ATierableGlobalAudit.lean`](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/ATierableGlobalAudit.lean).

---

## 1. Elimination classes

| Class | Meaning | Required action |
|---|---|---|
| `E0 FINITE` | Finite algebraic, combinatorial, or measure-theoretic identity whose statement is already concrete. | Prove directly in Lean; remove the local research axiom without changing downstream theorem types. |
| `E1 RECONNECT` | Exact theorem exists in another frozen source package, but the current lightweight adapter uses an external stub. | Import or port the exact source closure, then replace the stub by a theorem projection. |
| `E2 IDENTIFY` | Abstract endpoint is inhabited, but its fields are not definitionally the intended arithmetic, spectral, or PDE object. | Construct an exact normalization-preserving object isomorphism or transport theorem. |
| `E3 BRIDGE` | Cross-family transport package is visible as an axiom. | Build the bridge from explicit zeros, factors, embeddings, or Cayley-defect comparison. |
| `E4 UNIFORM` | Fixed-test or pointwise information exists, but a moving, uniform, cofinal, or mixed-family estimate is missing. | Prove the required quantified analytic estimate without silently strengthening the input. |
| `E5 MASTER` | A large conjectural work package such as `WX_MASTER_AHVR` or the five-formulation atlas. | Prove sector identity and equivalence ribs from concrete analytic data. |
| `E6 PDE/PROBABILITY` | Native NSE/GGH, Gaussian, zero-defect, or selected-representation provider. | Prove the native analytical theorem in the registered spaces and exact quantifier order. |
| `ISOLATE` | A target-backed axiom useful for historical tests but circular for a proof of that target. | Keep in an explicitly isolated package; never promote into the canonical AX basis. |

A small axiom count is not by itself progress. Replacing a narrow visible axiom
with a stronger opaque structure is a regression unless every new field and
normalization is exposed.

---

# 2. Priority order

## Priority 0 — preserve anti-circularity

The following declarations are not acceptable foundations for proving their
own terminal targets:

```text
LanglandsAssembly.Hypothesized.grandRHPlusPackage
AttackOnTPC.AxiomaticFixedAnchor.AX03_COFINAL_SHIFTED_SPECTRAL_PAIRS
AttackOnTPC.WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN
AttackOnYM.AX_NSE_B_T3_OBSTRUCTION.
```

They may remain in isolated investigation modules, but their downstream
conclusions must be labelled target-backed or conditional.

### Required invariant

```text
canonical AX batch
  must not contain
GRAND_RH_PLUS, UNIVERSAL_RH_PLUS, TPC, StrongGoldbach, native GGH,
MMSM, ZeroDefect, or an equivalent reformulation of one of those targets.
```

The existing `AxiomEndpointBatch` respects this invariant. Future refactoring
must preserve it.

---

## Priority 1 — prove finite and local identities first

These are the most favorable axiom-removal candidates because they do not
require resolving a major global conjecture.

### P1.1 Goldbach parity-energy identity

Current axiom:

```lean
GoldbachConjecture.Investigation.parityEnergyIdentity :
  GoldbachConjecture.FiniteCore.ParityEnergyIdentity
```

Exact target:

```text
E_plus(N) - E_minus(N)
  = phi(N) * (weightedCount(N) - diagonal(N))
```

for each even `N >= 4`.

**Recovery route:** finite Dirichlet-character orthogonality, explicit diagonal
separation, finite-sum reindexing, and normalization checks. This theorem should
be proved independently of any positivity or asymptotic estimate.

**What it unlocks:** `pair_of_parityGap` becomes free of research axioms. It
does not close Strong Goldbach; the actual positive parity gap and finite base
remain separate.

### P1.2 Small finite reindexing and prefix identities

Candidate groups:

```text
Collatz PrefixInput finite parity/affine identities
Collatz FiniteReindexing
TPC finite rational-certificate algebra
odd-zeta finite Gram and moment identities.
```

Each should be split into:

1. exact finite identity;
2. positivity or asymptotic premise;
3. target receiver.

Only item 1 belongs in the first elimination batch.

### P1.3 Structural MMSM/QE source audit

The current `MMSM` and `QUANTUM_EXCLUSION` core identities are written as
theorems rather than research axioms. The focused audit module should verify
that these roots depend only on standard Lean axioms and the declared local
foundation:

```text
QUANTUM_EXCLUSION
CertificateFamily.domain_mass
CertificateFamily.zeroDefect_iff_prefix_full
frontier_iff_quantum_exclusion_and_null_gap
MMSM_iff_quantum_exclusion_and_null_gap
MMSM_of_routes.
```

This batch does not attempt the native zero-defect or Gaussian providers.

---

## Priority 2 — reconnect frozen external theorem packages

These adapters are strong, but their intended source proofs are described as
existing elsewhere. They are therefore preferable to attack before genuinely
new conjectural bridges.

### P2.1 H_XY package

Visible declarations:

```text
ATierHXY.HXY
ATierHXY.BanachExt
ATierHXY.HilbertRep
ATierHXY.HolExt
ATierHXY.HXY_THREE_FUNCTION_SPACE_EQUIVALENCES.
```

**Replacement objective:** import or port the exact FIX6 source predicates and
root theorem so that the adapter contains definitions and theorem projections,
not external proposition symbols and a theorem stub.

**Acceptance conditions:**

- exact source definitions, including `CancellationBudget.Admissible ⟨X,Y⟩`;
- no replacement by arbitrary proposition parameters;
- matching theorem type for every fixed `X,Y`;
- source-bound native dependency audit.

### P2.2 Riemann Cayley closure package

Visible declarations:

```text
ATierCayley.GolPhiCayleyZeroLoss
ATierCayley.ZetaCayleyZeroLoss
ATierCayley.GolPhiCayleySaturation
ATierCayley.GolPhiCayleyUnitEnergyPreservation
ATierCayley.CAYLEY_RH_A_TIER_CLOSURE_ATLAS.
```

**Replacement objective:** reconnect the actual Cayley definitions and the
four RH equivalences from the frozen source package. The four criteria must not
be replaced by unnamed abstract propositions.

### P2.3 Structural Cayley identity package

Current package:

```lean
ATierGrandRHStructural.cayleyAxiomEndpointPackage
```

Fields to recover:

```text
off-line slope capture
cayleyDefect(σ)=0 iff σ=1/2
cayleyContraction(σ)=1 iff σ=1/2
unit energy saturation iff σ=1/2.
```

These are pointwise geometric identities and should be treated separately from
any family-level zero-loss claim. Recovering them does not prove RH or Grand RH.

### P2.4 Dirichlet-GRH identity adapter

Current visible inhabitant:

```lean
ATierableDirichletGRHIdentities.identities
```

The axiom-free core already contains structures and generic theorem atlases.
The remaining task is to connect every selected external equivalence root to
that core without introducing an RH or GRH inhabitant.

---

## Priority 3 — exact object identification

These are often more important than proving another equivalence. The project
already has many equivalence atlases; their usefulness depends on proving that
the abstract object is the actual arithmetic or PDE object of interest.

### P3.1 Principal endpoint compatibility

Current axiom:

```lean
LanglandsAssembly.Hypothesized.principalEndpointCompatibility
```

It must identify the selected principal datum with the registered QQRH, HVR,
AHVR, and AHVRPNT objects while preserving:

```text
test-function class
prime-statistic normalization
zero multiplicities
spectral measure
resolvent normalization
determinant/amplitude convention
Cayley coordinate and center.
```

A partial fieldwise similarity is insufficient. Every downstream theorem that
uses definitional equality or an exact formula must be covered.

### P3.2 Principal AHVRPNT versus actual-character reconstruction

The central endpoint `PrincipalAHVRPNT` is abstract. The separate axiom

```lean
AHVRPNTSharpCutoff.ahvrpntUnconditional
```

uses actual primitive Dirichlet characters and explicit prime/zero statistics.
The two objects should not be conflated. The elimination route is either:

1. recover full AHVR and derive the historical actual-character theorem with
   its original premise; or
2. prove the premise-free actual-character statement directly.

The second route is substantially stronger. A compiler pass cannot decide that
strength difference.

### P3.3 HVR object alignment

The registered positive resolvent supplies an abstract probability measure and
Hausdorff moment sequence. Applications to completed-L packets, prime-pair
correlation, BKQR moments, or NSE graph operators each need an exact separate
identification. One generic name such as “HVR” is not a transport theorem.

---

## Priority 4 — cross-family Cayley bridges

These bridge packages have very high downstream reach.

### P4.1 Dedekind to Grand forward transport

Current package field:

```text
PositiveDedekindCayleyReduction A K F.
```

It must show that every relevant family-zero defect is nonnegative and
controlled by genuine Dedekind-zero defects for the same selected families.
Alternative sufficient constructions already represented in the source are:

```text
exact zero cover
real-part zero cover
finite positive Dedekind Cayley decomposition.
```

A proof must specify the map from every Langlands zero datum to its Dedekind
witness and the coefficient positivity used by the defect comparison.

### P4.2 Grand to Dedekind reverse embedding

Current package field:

```text
DedekindSubfamilyEmbedding K F.
```

This is logically independent of positive reduction. It is required for
`GRAND_RH_PLUS F -> DEDEKIND_RH K` and therefore for the full equivalence, but
not for the forward Dedekind-to-Grand implication.

### P4.3 Grand to Universal forward transport

Current design-stage field:

```text
GrandToUniversalCayleyTransport A F U.
```

This is the additional construction needed for the minimal forward chain

```text
DEDEKIND_RH K -> GRAND_RH_PLUS F -> UNIVERSAL_RH_PLUS U.
```

It should be attacked before the reverse universal embedding, because it yields
the desired forward closure under strictly weaker assumptions.

### P4.4 Universal to Grand reverse embedding

Current optional field:

```text
GrandSubfamilyEmbedding F U.
```

This upgrades the forward chain to the six-node equivalence. It is lower
priority than the forward transport unless the immediate target is an exact
three-node equivalence rather than a one-way Universal-RH-plus consequence.

### Recommended bridge order

```text
positive Dedekind reduction
  -> Grand-to-Universal forward transport
  -> Dedekind subfamily embedding
  -> Grand subfamily embedding.
```

This order first closes the weakest useful implication, then adds reverse
strength one edge at a time.

---

## Priority 5 — eliminate the two MASTER_PACKAGE work inputs

The strongest cross-program closure currently has two unresolved packages.
They are not hidden axioms and should remain explicit until constructed.

### P5.1 `WX_MASTER_AHVR`

Exact target:

```text
for every MasterSector,
AHVRSectorStatement U REGISTERED_AX_INPUTS sector.
```

The six sectors are:

```text
zeroLine
onePoint
affineCorrelation
affineTail
twinPair
goldbachReflection.
```

The correct proof strategy is not to prove six unrelated conjectures and then
bundle them. It is to construct one common AHVR correlation identity and prove
that each sector is a restriction or specialization of the same kernel,
normalization, and limiting operation.

**Required uniformity checks:**

- one common test-function and cutoff convention;
- a single normalization of prime and zero statistics;
- sector restriction commutes with the limiting operation;
- fixed-shift and reflection sectors are not inferred from unrelated averages;
- no Challenger predicate is used as a premise.

### P5.2 `WX_MASTER_EQUIVALENCE_ATLAS`

Exact pointwise ribs:

```text
AHVR ↔ GP
GP ↔ HVR
HVR ↔ BKQR
BKQR ↔ Herglotz
```

The concrete interfaces currently encode:

```text
GP       trace-density convergence
HVR      resolvent/Stieltjes-residue convergence
BKQR     two Hausdorff moment towers
Herglotz analytic-profile convergence.
```

Each equivalence should be proved at the sector level. A global equivalence
that loses the sector index is too weak for the current package.

### Dependency consequence

Once P5.1 and P5.2 are constructed, the current source proves:

```text
MASTER_PACKAGE
+ Universal RH
+ sharp AHVRPNT
+ Dickson
+ Hardy-Littlewood
+ Twin Primes
+ Strong Goldbach.
```

Because of this reach, every proof of either WX package requires an explicit
anti-circularity audit.

---

## Priority 6 — local prime-correlation frontiers

### P6.1 TPC fixed-anchor summability

```lean
AX01_CRITICAL_ANCHOR_SUMMABILITY
```

This is a genuine analytic summability statement about the literal critical-
line zero kernel. It is weaker than TPC and should be proved independently.

### P6.2 Fixed-anchor window identity

```lean
AX02_FIXED_ANCHOR_WINDOW_MATCH
```

This is the exact Hadamard/Euler/Abel matching theorem. It must retain the
restriction to the critical-line zero data appearing in its statement.

### P6.3 Shifted spectral pairs

```lean
AX03_COFINAL_SHIFTED_SPECTRAL_PAIRS
```

Under the anchor match this is already TPC-strength. It is therefore a terminal
arithmetic frontier, not a harmless analytic lemma. A direct proof would be a
TPC proof through this route.

### P6.4 Independent Weil route

```text
AX_WEIL_ZERO_KERNEL_SUMMABILITY
AX_WEIL_BAND_EXPLICIT_FORMULA
AX_WEIL_COFINAL_SHIFTED_MARGIN.
```

Recommended order:

1. derive zero-kernel summability from the fixed-anchor route where possible;
2. prove the actual Weil-band explicit formula with exact ratio readout;
3. leave the cofinal shifted margin as the final TPC-strength input.

Universal RH or principal-strip RH does not automatically imply the shifted
margin.

---

## Priority 7 — moving-test and family-uniform analysis

The repository repeatedly reaches a boundary where a theorem is valid for each
fixed test or character but the application needs a moving or growing family.
These are separate mathematical obligations.

Main examples:

```text
AHVRPNT fixed compact test -> moving cutoff window
character-dependent raw estimate -> growing Gauss-weighted family
fixed conductor -> uniform conductor family
pointwise certificate budget -> cofinal high-mass certificate schedule
fixed Fourier cutoff -> self-consistent cutoff/threshold pair.
```

Every such promotion must state the uniform quantifiers and dependencies of
its constants. Terms such as “by compactness” or “the same estimate” are not a
replacement for a family-uniform theorem.

---

## Priority 8 — MMSM and QUANTUM_EXCLUSION native providers

The structural theorem layer is already sharply separated. The open providers
should be attacked in this order for each registered cell `(d, Omega, nu)`.

### P8.1 Fixed law and measurable model

Construct one centered full-support Gaussian law for each `(d, Omega)`, fixed
before viscosity, horizon, or budget varies. Instantiate the selected GGH model
and prove measurability of its admitted trace event.

### P8.2 Native soundness

Construct `NativeSpine M` so that every selected exact global GGH witness has
ordinary NSE readout and every admitted trace is physically regular.

### P8.3 Action-domain identification

Prove the exact equality

```text
regularityDomain A = M.regular.
```

A one-way continuation criterion is insufficient for the current equivalence.
If only one direction is available, expose a weaker receiving theorem rather
than asserting equality.

### P8.4 Physical zero defect

Prove one of the equivalent formulations:

```text
ZeroDefect μ A
μ(regularityDomain A)=1
all finite-horizon infinite-action events are null
certificate prefix masses exhaust one
finite-observation upper bounds have zero infimum.
```

The equivalence atlas reduces the choice of formulation; it does not prove any
of them.

### P8.5 Selected-representation gap

Separately prove

```text
μ(M.regular \ M.admitted)=0.
```

Physical almost-sure regularity does not imply selected GGH coverage without
this lift result.

### P8.6 All-cell assembly

Only after P8.1–P8.5 hold for every finite `d >= 2`, both domains, and every
positive viscosity should `MMSM_of_routes` be used as the universal capstone.
A T3 or R3 specialization is not the universal theorem.

---

## Priority 9 — native GGH graph inversion

The finite-Gram candidate reduces exact graph inversion to:

```text
global C2 certificate flow
+ uniform finite-packet coercivity
+ native uniqueness.
```

The most important unresolved object is the finite-packet spectral mass floor
along the actual heat-seed flow:

```text
||E_[delta,infinity)(G_U,m) F(U)||^2 >= theta ||F(U)||^2.
```

A proof must use finite-rank path-space tangent libraries, including temporal
truncation. A spatial Fourier band alone is not generally finite rank in the
registered path space.

This route should remain separate from the measure-one MMSM route:

```text
universal exact GGH admission  => MMSM-type coverage,
MMSM measure one               != universal exact GGH admission.
```

---

# 3. Downstream-impact table

| Replacement target | Direct downstream reach | Circularity risk | Recommended class |
|---|---|---:|---|
| Goldbach parity-energy identity | removes one local finite axiom; preserves positivity frontier | low | `E0 FINITE` |
| H_XY source reconnection | RH/HXY/function-space atlas and all consumers | medium | `E1 RECONNECT` |
| Cayley source reconnection | RH Cayley atlas and family zero-loss geometry | medium | `E1 RECONNECT` |
| principal endpoint compatibility | connects abstract native endpoints to selected family | high | `E2 IDENTIFY` |
| positive Dedekind reduction | Dedekind RH -> Grand RH-plus | high | `E3 BRIDGE` |
| Grand-to-Universal transport | Grand RH-plus -> Universal RH-plus | high | `E3 BRIDGE` |
| two reverse embeddings | full Universal/Grand/Dedekind equivalence | high | `E3 BRIDGE` |
| AHVRPNT moving/family uniformity | TPC, odd zeta, Collatz, master sectors | high | `E4 UNIFORM` |
| `WX_MASTER_AHVR` | all six MasterPackage challengers | extreme | `E5 MASTER` |
| five-formulation atlas | complete AHVR/GP/HVR/BKQR/Herglotz identity | extreme | `E5 MASTER` |
| MMSM physical zero defect | measure-one regularity for one cell | extreme | `E6 PDE/PROBABILITY` |
| selected GGH null gap | converts physical regularity to MMSM admission | extreme | `E6 PDE/PROBABILITY` |
| GGH finite-packet coercivity | universal exact graph inversion | extreme | `E6 PDE/PROBABILITY` |

---

# 4. Prepared static audit targets

The following source modules are now prepared for future explicitly assigned
native dependency readout.

## Cross-number-theory audit

```text
package: sieg-und-heil
target: +MasterPackage.ATierableGlobalAudit:leanArts
source: sieg-und-heil/MasterPackage/ATierableGlobalAudit.lean
```

It prints dependencies for:

- canonical and extended Langlands roots;
- forward and full Universal/Grand/Dedekind closures;
- the two-WX MasterPackage capstones;
- fixed-anchor and Weil TPC admissions;
- Goldbach parity-energy receivers.

## MMSM/QE audit

```text
package: B-Tier-Lean-Tree-Mirror
target: +BTierLeanTreeMirror.ATierableGlobalAudit:leanArts
source: B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/ATierableGlobalAudit.lean
```

It prints dependencies for:

- physical zero-defect equivalences;
- ordered certificate exhaustion;
- finite-observation receivers;
- physical-to-selected bridge identities;
- all-cell MMSM assembly.

No worker is assigned by this document. A future native request must bind the
exact published source commit, package, target, and explicitly selected E-backed
worker.

---

# 5. Promotion gates

An axiom candidate may move from “A-Tierable” to recovered theorem only when all
of the following are available:

1. exact replacement declaration with unchanged or explicitly versioned type;
2. proof body or exact imported source theorem;
3. object-identification and normalization theorem where applicable;
4. no target or equivalent target appears among the assumptions;
5. explicit native worker assignment and immutable request binding;
6. matching native result and dependency readout;
7. no `sorryAx` or unreported research axiom in the theorem dependency set;
8. separate final certification;
9. separate database admission;
10. authorized publication record bound to the exact source.

Until then, the current visible axiom should remain visible. Hiding it behind a
definition, instance, `Nonempty` wrapper, or copied endpoint package does not
constitute elimination.

---

# 6. Recommended next proof batches

```text
Batch A: prove Goldbach parity-energy identity and other finite local identities.
Batch B: reconnect H_XY, Riemann Cayley, structural Cayley, and Dirichlet-GRH sources.
Batch C: prove principal endpoint compatibility and exact normalization maps.
Batch D: construct positive Dedekind reduction and Grand-to-Universal transport.
Batch E: add reverse embeddings only after the forward chain is stable.
Batch F: attack WX_MASTER_AHVR sector identity.
Batch G: prove the pointwise AHVR/GP/HVR/BKQR/Herglotz atlas.
Batch H: construct per-cell MMSM native, Gaussian, zero-defect, and null-gap providers.
Batch I: attack native GGH finite-packet coercivity and graph inversion.
```

The order is deliberate: finite proof recovery and source reconnection should
reduce uncertainty before the project spends effort on the major analytic
frontiers. No batch changes the frozen project goal or promotes historical
evidence.
