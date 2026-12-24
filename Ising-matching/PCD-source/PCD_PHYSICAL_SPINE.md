# PCD31 physical attachment spine (PreLean)

Primary goal: analytically attach the existing verified ordered box value to
the actual cubic Bernoulli critical threshold. No G-function construction,
diagonal rate, numerical threshold or external problem submission.

The opt-in Lake library `PCDPhysicalSpine` keeps the seven source modules
separate from the default target:

| Stage | Module | Source-level role |
|---|---|---|
| S01 | SetLaw | Actual countable set-Bernoulli law, finite exact weights, unrestricted cluster event |
| S02 | RestrictionLaw | Generic finite restriction law and exact finite set event sum |
| S03 | LatticeTransport | Centered integer geometry, explicit box vertex equivalence and edge embedding |
| S04 | BoundaryMass | Finite connected-event mass, measurable restriction and two explicit transport premises |
| S05 | InfiniteEvent | First-exit path argument, nested one-arm events, infinite-event intersection |
| S06 | CriticalIdentity | Continuity from above and ordered physical threshold receiver |
| S07 | ConditionalAdmission | Bundled local transport inputs and conditional formal closure |

The independently defined `physicalPC31` is the infimum of parameters with
positive infinite-origin probability under the set-Bernoulli product law.
The intended endpoint is

```lean
theorem PC31_CONDITIONAL_FORMAL_CLOSURE
    (H : PC31PhysicalTransport) :
    pcdOrderedValue pcdBondBoxes = physicalPC31
```

H has only two fields: (1) the pushforward law for the actual finite box
edge restriction, and (2) pointwise path/event correspondence. It does
not assume equality of thresholds, an infinite-volume identification,
or any rate. The generic marginal law and exact finite event sum are
developed in S02; the remaining work instantiates that law on the actual
box embedding and matches finite reachability to lattice reachability.

All new sources are PreLean until independently native-verified. The
existing `Spine.PCDBondOrderedAttachment` target passed Leaner-03 r2
(source 567d309, run 51631886362). That is not a receipt for these new
modules or conditional admission. No unconditional closure is claimed.
