# Dimension and domain assembly identity atlas

**Branch:** `main`  
**Classification:** `STATIC_ALL_CELL_ASSEMBLY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** exact logical and measure-theoretic receiving theorems are
identified below. They do not construct the native cell models, fixed laws,
coverage providers, or cross-domain transports.

Primary sources:

```text
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Common.lean
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Window.lean
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Action.lean
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/PrefixTightness.lean
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/CappedTightness.lean
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Frontier.lean
MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/ConditionalCore.lean
MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMObjects.lean
PriorityBase/CanonicalIdentities/XRegular/QFAClosureEdges.lean
endpoints/STRONG_MEASUREMAN_THEOREMS.md
```

This register distinguishes:

```text
direct per-cell assembly;
choice of window or action coverage inside each cell;
null-gap mass transfer;
optional periodic/whole-space obstruction transfer;
optional T3/R3 Strong Measureman transfer.
```

Direct all-cell assembly does not logically require a cross-domain equivalence.

---

## 1. Canonical cell index

The active MMSM cell index is

```lean
inductive Domain
  | torus
  | wholeSpace

abbrev Case := {d : Nat // 2 <= d} × Domain
abbrev RealViscosity := {nu : Real // 0 < nu}.
```

Thus the final quantifier range is literally:

```text
every finite dimension d >= 2;
both registered domains T^d and R^d;
every positive viscosity.
```

A cell model contains:

```text
selected witness type;
exact trace map;
ordinary regularity set.
```

Its admitted set is the range of the selected trace map.

---

## 2. Native soundness chain

`NativeSpine M` records the load-bearing order:

```text
M4 ambient graph/Hilbert structure
  -> M3 actual ordinary NSE readout
  -> M1/M2 selected representation/readout structure.
```

The theorem

```lean
NativeSpine.soundness
```

extracts:

```text
M.admitted subset M.regular.
```

This is one-way soundness. It does not prove that every regular datum is
selected, that the admitted event is measurable, or that it has full mass.

---

## 3. Frontier at one cell

For one data type, fixed law, and selected model:

```lean
FrontierAt mu M :=
  MeasurableSet M.admitted
  and M.admitted subset M.regular
  and mu M.admitted = 1.
```

The analytical branches are normalized to the single output:

```lean
CoverageRoute mu M := mu M.admitted = 1.
```

Therefore a cell frontier has exactly three independent components:

```text
measurability;
native soundness;
full selected mass.
```

---

## 4. Full mass across a null gap

The theorem

```lean
full_of_null_gap
```

states:

```text
mu(W)=1
and mu(W \ A)=0
----------------
mu(A)=1.
```

This is the common mass-transfer theorem for both finite-window and physical
action routes.

It is an exact measure identity. It does not prove the initial full-mass event
or the gap nullity.

---

## 5. Frontier separates the two exceptional sets

From one proved `FrontierAt mu M`, the theorem

```lean
frontier_null_exceptions
```

derives:

```text
mu(M.regular^c)=0;
mu(M.regular \ M.admitted)=0.
```

The first is the physical irregularity exception. The second is the selected
representation gap. They are logically distinct even though both follow from a
proved full selected frontier.

Before the frontier is proved, neither may be silently substituted for the
other.

---

## 6. Window coverage route

For one decreasing finite-window family, `window_mass` proves:

```text
mu(all-window admitted)
  = inf_m sup_k mu(finiteTraces(m,k)).
```

The inner finite-budget sections increase to the full event at horizon `m`; the
outer horizon events decrease to the all-window event.

If every horizon's finite sections exhaust mass one and the all-window to
selected-global gap is null, then:

```lean
coverage_of_sections:
  CoverageRoute mu M.
```

If the selected model realizes the all-window trace image exactly, the gap
vanishes definitionally:

```lean
coverage_of_realization.
```

Open work remains in:

```text
finite-section measurability;
full mass at each horizon;
exact selected realization or a null realization gap.
```

---

## 7. Physical action coverage route

Let `B(m,n,a)` be the physical cutoff budgets. If every nonregular datum lies
in a countable union of infinite-supremum budget events, every such event is
null, and the regular-to-selected gap is null, then:

```lean
coverage_of_cutoffs:
  CoverageRoute mu M.
```

The theoremic chain is:

```text
countable cutoff-event nullity
  -> physical irregular set null;

physical regular set full mass
  + selected lift gap null
  -> selected admitted set full mass.
```

Again, the theorem does not prove cutoff-event nullity or the lift gap.

---

## 8. Prefix-tightness bridge

For projected cutoffs `C_n` dominated by a full budget `K`, with

```text
K=infinity -> C_n -> infinity,
```

`cutoffTailMass_bounds` places the infinite-budget mass below the `liminf` of
every finite-threshold cutoff tail and places the `limsup` below the full-budget
tail.

The live provider is:

```lean
def PrefixTightness mu C : Prop :=
  forall epsilon>0,
    exists M,
      frequently n atTop,
        mu.real {a | M < C_n(a)} < epsilon.
```

The theorem

```lean
infiniteBudget_null_of_prefixTightness
```

gives:

```text
PrefixTightness
+ domination
+ escape
----------------
mu {K=infinity}=0.
```

Applying this separately to every outer cutoff family and then invoking the
action route gives:

```lean
coverage_of_prefixTightness.
```

The theorem does not construct prefix tightness.

---

## 9. Capped-burst bridge

For a nonnegative measurable observable `W` and cap `x`, the exact scalar
inequality is:

```lean
mu.real {x <= W} * x
  <= integral min(W,x) dmu.
```

A `CappedBurstPremise` supplies, for each requested tolerance:

```text
one high-mass band;
one nonnegative measurable evolved observable family;
one positive cap x;
one finite action threshold M;
pointwise domination below the cap;
frequently small capped expectations.
```

Then:

```lean
prefixTightness_of_cappedBurst:
  CappedBurstPremise -> PrefixTightness.
```

and therefore:

```lean
coverage_of_cappedBurst:
  one capped-burst provider for every outer family
  + domination
  + escape
  + null lift gap
  -> CoverageRoute.
```

The evolved observable and capped expectation estimate remain the analytical
work. Pathwise burst estimates alone do not supply them.

---

## 10. Route choice may vary by cell

The generic theorem

```lean
frontierOfRoutes
```

allows:

```text
for each dimension/domain cell i and viscosity nu,
choose either a window route or an action route.
```

The choice may vary with both the cell and viscosity. No global commitment to
one analytical method is required.

The broader `closureOfNodes` theorem assembles seven dependency nodes:

```text
mass transfer;
finite-section exhaustion;
window full mass;
window-route frontier receiver;
action-route frontier receiver;
per-cell route selection;
frontier-to-two-null-exceptions.
```

From per-cell measurability, soundness, and route availability it concludes:

```text
all cell frontiers;
physical irregularity null in every cell;
selected representation gap null in every cell.
```

This is a logical assembly theorem. Every analytical node remains an explicit
premise.

---

## 11. Direct all-dimensional MMSM assembly

The final proposition is:

```lean
def MMSM : Prop :=
  forall i : Case, forall nu : RealViscosity,
    FrontierAt (mu i) (M i nu).
```

The capstone

```lean
MMSM_of_routes
```

requires, in every cell:

```text
one fixed probability law;
one NativeSpine;
measurability of the admitted event;
one CoverageRoute.
```

It then returns all-dimensional, both-domain MMSM directly.

The strengthened theorem

```lean
MMSM_with_exceptions
```

returns the same global frontier together with the two null exception sets in
every cell.

No theorem comparing torus and whole-space cells is used by this direct
assembly.

---

## 12. Optional periodic/whole-space regularity transfer

In the separate QFA/NSE domain lane, define the directed obstruction transfers:

```text
PeriodicToWhole3;
WholeToPeriodic3.
```

The theorem

```lean
AttackOnStokes.QFAEquivalence3.BottomUp.edge_domains
```

proves:

```text
both directed obstruction transfers
  -> periodic NSE regularity iff whole-space NSE regularity
     at each positive viscosity.
```

This is an exact conditional equivalence theorem. Neither directed transfer is
constructed by it.

It concerns the registered three-dimensional obstruction notions. It does not
automatically transfer fixed Gaussian laws, GGH selected traces, or Strong
Measureman mass statements.

---

## 13. Optional T³/R³ Strong Measureman transfer

The lateral target

```text
T3_STRONG_MEASUREMAN_IFF_R3_STRONG_MEASUREMAN
```

would need stronger data than ordinary regularity equivalence:

```text
prescribed-law transport;
measurability transport;
native action/readout identification;
selected GGH soundness;
representation-gap transfer;
full-mass or null-event transfer.
```

Current status:

```text
T3 endpoint open;
R3 endpoint open;
conditional transfer theorem open;
unconditional equivalence open.
```

This transfer is optional for the project goal because direct `MMSM_of_routes`
can receive independent providers in every cell.

---

## 14. Direct assembly versus transfer architecture

```text
DIRECT:
  for every cell independently:
    NativeSpine + measurable admitted event + CoverageRoute
  --------------------------------------------------------
  MMSM.

TRANSFER:
  prove selected source cells;
  transport laws, actions, readouts, soundness, and null gaps
  to other cells;
  --------------------------------------------------------
  produce the missing per-cell providers;
  then invoke the same direct capstone.
```

Transfer is a method for manufacturing providers, not an alternative logical
meaning of MMSM.

---

## 15. Strength classification

| Item | Strength class | Boundary |
|---|---|---|
| `Case`, `Model`, `FrontierAt`, `MMSM` | definitions | No provider inhabitation. |
| `NativeSpine.soundness` | exact receiver | Native spine remains a provider. |
| `full_of_null_gap` | exact measure theorem | Full source mass and null gap remain premises. |
| `frontier_null_exceptions` | exact consequence | Requires a proved frontier. |
| `window_mass` | exact measure identity | Finite-section exhaustion remains open per application. |
| `coverage_of_sections` | conditional receiver | Requires full horizon mass and null realization gap. |
| `coverage_of_cutoffs` | conditional receiver | Requires physical cutoff-event nullity and null lift gap. |
| prefix/capped bridges | conditional receivers | Tightness or capped expectations remain open providers. |
| `frontierOfRoutes` / `closureOfNodes` | exact logical assembly | Does not prove any node. |
| `MMSM_of_routes` | final receiver | Requires one complete provider packet per cell. |
| ordinary NSE domain equivalence | conditional equivalence | Requires both obstruction transfers. |
| T³/R³ Strong Measureman equivalence | open target | Requires law- and representation-preserving transfer. |

---

## 16. Anti-overstatement rules

Do not infer:

```text
one T3 frontier -> all-dimensional MMSM;
ordinary NSE A/B equivalence -> fixed-law Strong Measureman equivalence;
null regularity exception -> null selected representation gap;
positive-mass small sector -> full mass;
individual cutoff finiteness -> prefix tightness;
route-selection theorem -> existence of a route;
source publication -> native work pass.
```

No assistant-local Lean, Lake, kernel audit, hashing, worker assignment, status
polling, or evidence promotion was performed for this atlas.
