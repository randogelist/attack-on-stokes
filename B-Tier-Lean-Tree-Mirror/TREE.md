# Final B-Tier Lean Tree

This document fixes the ordering used by `BTierLeanTreeMirror`. It is a goal
and dependency tree, not a proof-status promotion.

## 1. Quantified shell

A cell is indexed by:

```text
finite d ≥ 2
Ω = T^d or R^d
ν > 0
```

The Gaussian law is indexed only by `(d, Ω)`. It is fixed before varying
viscosity, finite horizon, or certificate/action budget.

The cell conclusion contains exactly two clauses:

```text
selected exact global traces are ordinarily globally regular
selected exact global traces have probability one under the fixed law
```

## 2. Native representation trunk

The public labels remain M1--M6, but the proof dependency is presented as:

```text
M4 ambient critical Stokes graph
  -> M3 exact ordinary NSE readout
  -> M1/M2 representation and equal-readout quotient
  -> compatible global representation
```

### M4

Owns the critical trace/forcing coordinates, complete Stokes graph, heat lift,
Duhamel response, domain conventions, low-frequency treatment, smooth reference
density, and calibrated linearized response.

### M3

Turns a strict calibrated witness into an ordinary unforced NSE trajectory at
the original trace, with the selected pressure gauge and overlap uniqueness.

### M1/M2

Identifies the native witness quotient by equality of initial readout with the
already-regular smooth domain. The fallback retraction does not prove exact
admission outside that domain.

### Globalization

Uses compatible finite horizons or a proved same-trajectory prefix/tail splice.
A finite-horizon witness is not automatically a global witness.

## 3. Geometric rib

M5 and M6 branch from the represented regular domain:

```text
M1/M2
  +-> M5 local Frechet-Lie tangent structure
  +-> M6 density and accessible-frontier geometry
```

These nodes remain canonical parts of the MMSM model but do not by themselves
supply probability-one coverage.

DU/EH and the M7/M8 fork attach here:

```text
M5/M6 -> DU/EH -> M7 universal exact admission
                  or
                  M8 actual accessible endpoint witness
```

MMSM can coexist with M8 when the exceptional set is nonempty but null.

## 4. Selected measurable model

The probability theorem uses a selected measurable global family, not an
unqualified raw witness collection. It must expose:

- exact original trace;
- measurable global admission;
- ordinary regularity event;
- fixed completed Gaussian law;
- trace-preserving horizon restrictions;
- compatible-family realization or an almost-sure substitute.

This produces the selected trace event `A_infinity` and deterministic
soundness `A_infinity ⊆ Reg_infinity`.

## 5. Window route

```text
finite chart sections
  + horizon restriction
  + exact selected realization or almost-sure realization
  + finite chart mass under the fixed law
  -> window assembly
  -> Frontier cell
```

The route keeps separate:

- exhaustion of each finite-window trace image;
- probability-one mass on every window;
- compatibility across windows;
- realization in the selected global model.

Window mass alone does not choose a compatible global representative.

## 6. Action route

```text
physical cutoff/action criterion
  + fixed-law action estimate
  + global regular-trace lift
  -> physical assembly
  -> Frontier cell
```

The Checkpoint_Mejor supplies are classified as follows:

- QFB and Weak Fourierman: deterministic same-path support;
- fixed-law action estimate: load-bearing probability input;
- domain equivalence: optional transfer mechanism;
- `measureman_B`: changing-law result, retained but not substituted for the
  fixed-law estimate.

The regular-trace lift can be direct or obtained from finite-window native
representation plus restriction and global realization.

## 7. Failure split

Under selected-readout soundness:

```text
S_mu \ A_infinity
  = (S_mu \ Reg_infinity)
    disjoint-union
    (Reg_infinity \ A_infinity)
```

The action route closes the physical breakdown defect and the representation
or selected-lift defect. The window route may instead establish full mass
directly through all finite windows and global realization.

## 8. Per-cell route selection

A `CellAssembly` contains:

```text
CommonEvidence
NativeSpine
RouteEvidence = WindowRoute or ActionRoute
frontier bridge for each route
```

`CellAssembly.closes` applies the native M4 -> M3 -> M1/M2 -> global chain and
then the selected route. It returns the two-clause `FrontierClaim.Holds`.

## 9. Universal assembly

`AllDimensionsAssembly` requires a `CellAssembly` for every:

```text
Case = (d ≥ 2, torus or whole space)
PositiveViscosity
```

`AllDimensionsAssembly.closes` then yields `MMSMAllDimensions`.

No theorem at one dimension or one domain discharges a different matrix cell.
Directed transfer can be used to construct a target cell only after its exact
probabilistic and native hypotheses are proved.

## 10. Separate branches

The following remain visible but are not dependencies of the capstone:

- M7 universal exact-datum admission;
- M8 accessible-endpoint obstruction witness;
- M9/M10 forced FDSN and critical compensation;
- M11 optional threshold comparison;
- changing-law Measureman asymptotics;
- optional dimension/domain transfer.

## 11. Evidence discipline

This tree distinguishes:

```text
source prepared
B-Tier derivation
conditional Lean contract
native work pass
exact theorem audit
A-Tier closure
final certification
```

No state later in that list follows merely from the existence of this mirror.
