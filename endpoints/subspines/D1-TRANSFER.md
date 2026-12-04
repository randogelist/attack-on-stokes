# D1-TRANSFER · NSE_AB_DIMENSIONAL_EXTENSION

**B-Tier status:** open beyond the reductions and conditional constructions below.  
**Role:** lateral domain/dimension comparison route; not a load-bearing dependency of the direct MMSM Frontier assembly.

## Canonical sources

- Logical reduction: [`Spine.Bridges.D1_TRANSFER`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1_TRANSFER.lean)
- Finite-horizon GGH closure: [`D1GGHClosure.lean`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1GGHClosure.lean)
- Amplitude data and defect radius: [`D1AmplitudeData.lean`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1AmplitudeData.lean), [`D1DefectRadius.lean`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1DefectRadius.lean)
- Finite-step ray continuation: [`D1RayContinuation.lean`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1RayContinuation.lean)
- Scalar time-trace interface: [`D1TimeTrace.lean`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1TimeTrace.lean)
- Retained native comparison research: [`Spine/lateral/D1-TRANSFER/`](../../Spine/lateral/D1-TRANSFER/README.md)

## Target and scope

For each fixed finite dimension and positive viscosity, relate the universal whole-space and periodic propositions to the corresponding Fourier tests. Physical transfer is accepted only after the two domain-to-domain implications are independently supplied.

The native all-dimensional Euclidean datum is divergence-free Schwartz data. Extending a conclusion to a larger solenoidal `H∞` core requires a separate domain theorem.

At dimension three the logical identity is

\[
(A_\nu\leftrightarrow B_\nu)
\leftrightarrow
(O_{\mathbb R^3,\nu}\leftrightarrow O_{\mathbb T^3,\nu}).
\]

With the required per-domain analytic packages in a fixed dimension,

\[
(F_{\mathbb R^d}\leftrightarrow F_{\mathbb T^d})
\leftrightarrow
(A_d\leftrightarrow B_d).
\]

## B-Tier derivation

### S1 — Three-dimensional obstruction reduction

Negating universal whole-space regularity produces a datum with no global velocity-pressure pair. On the periodic side, a finite maximal front violates every preterminal continuation bound and cannot have a finite endpoint Fourier budget. Hence `¬A ↔ O_R` and `¬B ↔ O_T`, yielding the stated equivalence of questions.

The exact source reduction is `MethbokeAddon.NSEABReduction.equivalence_iff_obstruction_transfer`, together with the finite-front H¹ and endpoint-budget theorems.

### S2 — Per-domain Fourier tests

For each Euclidean datum, supply the native `WholeSpaceInputs`; for each periodic datum, supply the native `PeriodicInputs`. The resulting per-datum equivalences identify regularity with finiteness of the registered Fourier peak on every integer window. Quantifying over the native data classes gives

```text
A_d ↔ F_R
B_d ↔ F_T
```

under those packages.

### S3 — Two independent directions

Composition yields the equivalence of the two comparison questions, but not a physical construction. In the obstruction formulation:

```text
O_R → O_T  gives  B → A
O_T → O_R  gives  A → B
```

by contraposition. Neither implication follows merely from shared notation or from the equivalence of questions.

## Finite-horizon GGH closure

The GGH closure module connects the native M7 representation package in [`Spine/M07`](../../Spine/M07/RegularRepresentation.lean) to `ModifiedNSE.AllDimensions`.

For every positive integer horizon, assume a `GGHRegularRetraction` with exact initial readout onto the data admitting a native unforced solution on that slab. Given maximal fronts for every native datum:

| Declaration | Conclusion |
| --- | --- |
| `nse_iff_m7_readouts` | On each domain, universal global regularity is equivalent to exact readout on every positive integer horizon. |
| `nse_equivalence_iff_m7_transfer` | `A ↔ B` is equivalent to transfer of this exact-readout property in both directions. |
| `nse_closure_of_m7` | Exact readout on both domains closes both universal regularity propositions. |

A finite maximal lifetime is shorter than some integer horizon, so an exact readout on that slab contradicts maximality. Conversely, a global solution restricts to every slab and the retraction fixes admitted data.

The missing analytic input is still the calibrated native family with exact readout for every required datum and horizon. Dimensions zero and one have a separate direct source theorem in [`LowDimTransfer.lean`](../../Spine/lateral/D1-TRANSFER/LowDimTransfer.lean).

## Sufficient action bound on an amplitude ray

Fix one datum, one positive integer horizon, and one domain. Vary amplitude from zero to one. If the physical action at every admitted centre is bounded by `B`, the CE08 defect estimate supplies the common radius

\[
r_B=\frac{\nu}{4D}\exp\!\left(-\frac{108D^4}{\nu^3}B\right).
\]

Any positive integer `m` satisfying `m r_B > S`, where `S` is the critical norm of the datum, allows the ray to be crossed in `m` exact-readout steps. If amplitude one remains missing, then the action must exceed every finite bound at some admitted amplitude on that slab.

In the planar specialization, the energy and interpolation estimates give the corresponding explicit lower radius recorded in `D1DefectRadius.lean`. Applying this route in all dimensions still requires the actual CE08 admission estimate and a finite admitted-centre action bound for each native datum and horizon.

## Retained native results and open endpoints

The stable lateral package preserves:

- the direct `d ≤ 1` equivalence;
- the exact periodic planar theorem `planar_NSE_B`;
- three-dimensional literal/native contract adapters;
- finite-front energy escape;
- whole-plane weak velocity, stress, local compactness, and distributional Laplacian constructions;
- conditional pressure, uniqueness, smooth-prefix, and continuation arguments.

It does **not** yet provide:

- either general physical domain-transfer implication;
- a native whole-plane classical pair satisfying every compact-window Fourier moment;
- the reverse three-dimensional moment upgrade from the literal H0108 witness;
- a bound on the finite-endpoint localized vorticity-test deficit;
- assembly of scalar time-trace equality into equality of the selected velocity representatives and the full native contract.

## Evidence boundary

Historical Lean receipts are preserved as worked-through records in the retiring workflow tree. They do not verify the migrated lateral package, the current branch, or MMSM. No current work pass, final certification, database admission, or binary publication is asserted here.
