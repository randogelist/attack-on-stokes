# Native import register

[**Mathlib import index and nativization meter**](../../MATHLIB_IMPORTS.md) · [Mathlib-only transitive list](mathlib-imports.tsv)

The root index and meter refresh when the import lists are regenerated. To print the meter at any time, run `python3 ci/endpoint_meter.py` from the repository root.

| List | What it contains |
| --- | --- |
| [Direct external imports](direct-external.tsv) | One row per distinct external module named by project sources, with its current callers and any verified replacements. |
| [Every project import](project-imports.tsv) | Every direct importer/import pair from the active project modules, including local imports and Lean’s implicit `Init`. |
| [Transitive external imports](external-imports.tsv) | Every external module reached, its pinned package, its number of direct project callers, and any verified replacements. |
| [Verified replacements](replacements.tsv) | One `!=!` for each retired caller/import pair and the proof that took its place. Retired pairs stay here after their module disappears from the current import lists. |

## Verified replacements

`!=!` marks the named caller’s replacement. An external module can have a `!=!` at one caller and still be `open` elsewhere. The marker in this register applies to imports. The theorem register tracks endpoint closure separately. [T³ endpoint plan](../T3_STRONG_MEASUREMAN_PLAN.md)

| Mark | Retired import | Caller | Evidence |
| --- | --- | --- | --- |
| `!=!` | `Mathlib.Analysis.Real.Pi.Bounds` | `PriorityIdentities.FouriermanLattice` | The lattice shell proof now derives `1 ≤ 2 * Real.pi` from the sine at π/2 and `sin x ≤ x`. Lean confirmed that both `Pi.Bounds` and `Real.pi_gt_three` disappear from this caller’s entire import closure. [Proof](../../PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanLattice.lean) |
| `!=!` | `Mathlib.Tactic.Abel` | `Spine.M01.CriticalStokes` | Four tactic calls now use project proofs of the heat splitting, its recovery identity and the bilinear remainder. The additive lemmas compile with `Init` alone. [Additive proofs](../../Spine/M01/AddSub.lean) · [Caller](../../Spine/M01/CriticalStokes.lean) |
| `!=!` | `Mathlib.Tactic.Ring` | `Spine.M01.CriticalStokes` | In the energy splitting, orthogonality leaves a product by zero. The proof now applies the scalar multiplication-by-zero and addition-of-zero laws directly. The concrete real inner-product structure still comes through `GGH`. [Energy splitting](../../Spine/M01/CriticalStokes.lean) |
| `!=!` | `Spine.M07.RegularRepresentation` (project import) | `StrongMeasuremanWindows` | The window proofs use a project-native trace quotient and restriction maps. Lean rebuilds their complete source closure from `StrongMeasuremanWindowCore` and `Spine.M07.Readout` alone. [Window core](../../B-Tier-Major-Major/StrongMeasuremanWindowCore.lean) · [Readout](../../Spine/M07/Readout.lean) |
| `!=!` | `Mathlib.Algebra.Order.Chebyshev` | `Spine.Bridges.GraphFourierOrbits` | A maximal-coordinate bound supplies the radial frequency majorant in every finite dimension. Lean confirmed that Chebyshev and Rearrangement disappeared from this caller’s environment and that the public theorem type was preserved. [Radial moment proof](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/GraphFourierOrbits.lean) |
| `!=!` | `Mathlib.Analysis.Real.Pi.Bounds` | `Spine.Bridges.EuclideanSobolev` | The shared square-frequency estimate controls the Euclidean Fourier weight and its radial moment scale. [Caller](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/EuclideanSobolev.lean) · [Fourier scale proof](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/FourierScale.lean) |
| `!=!` | `Mathlib.Analysis.Real.Pi.Bounds` | `Spine.Bridges.SobolevProduct` | The shared square-frequency estimate bounds the Bessel weight in the continuous and lattice product estimates. [Caller](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/SobolevProduct.lean) · [Fourier scale proof](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/FourierScale.lean) |
| `!=!` | `Mathlib.Analysis.Real.Pi.Bounds` | `Spine.Bridges.WR05C_L5_TRACE_Native` | The shared square-frequency estimate bounds the first nonzero lattice eigenvalue. [Caller](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/WR05C_L5_TRACE_Native.lean) · [Fourier scale proof](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/FourierScale.lean) |
| `!=!` | `Mathlib.Topology.UniformSpace.UniformConvergence` | `QuasiFeffermanB.EnergyWeakContinuity` | Finite Fourier projections approximate each inner product under an eventual norm bound. The same filter lemma proves continuity on a set and the sequential limit in the QFB endpoint. [Pairing lemma](../../PriorityBase/CanonicalIdentities/Native/QuasiFeffermanB/EnergyWeakContinuity.lean) · [Sequence caller](../../PriorityBase/CanonicalIdentities/Native/QuasiFeffermanB/Endpoints/WeakH0Limit.lean) |
| `!=!` | `Mathlib.Topology.UniformSpace.CompactConvergence` | `StrongMeasuremanSynthesis` | The series majorant bounds the error on every compact set. The shared compact-open neighborhood lemma then gives convergence of the fields and their jets. [Synthesis](../../B-Tier-Major-Major/StrongMeasuremanSynthesis.lean) |
| `!=!` | `Mathlib.Topology.UniformSpace.CompactConvergence` | `MeasuremanSmoothFields` | Projecting the closed set of bad field/point pairs along a compact set gives uniform error neighborhoods. This identifies the continuous fields with a closed subspace of the complete function space on a countable compact exhaustion. [Compact tests and Polish-space proof](../../B-Tier-Mejor/MeasuremanSmoothFields.lean) |
| `!=!` | `Mathlib.MeasureTheory.Integral.Lebesgue.Markov` | `StrongMeasuremanCertificateProbability` | Integrating the threshold over the event and comparing with the full covariance trace proves `omittedGradient_tail_bound`. The finite-prefix certificate uses this project proof. The Markov module still loads transitively in this caller. [Proof](../../B-Tier-Major-Major/StrongMeasuremanCertificateProbability.lean) |
| `!=!` | `Mathlib.Topology.Semicontinuity.Basic` | `StrongMeasuremanActionContinuity` | A cutoff that exceeds the threshold gives an open neighborhood for the supremum. The closed budget section is the intersection of the individual closed cutoff sublevels. The module still loads transitively. [Proofs](../../B-Tier-Major-Major/StrongMeasuremanActionContinuity.lean) |
| `!=!` | `Mathlib.Tactic.ByContra` | `Spine.M02.CriticalAdmission` | The moment-bound proof uses the order on real squares directly. ByContra still loads through the construction of the real numbers. [Gauge proofs](../../Spine/M02/CriticalAdmission.lean) |
| `!=!` | `Mathlib.Tactic.Linarith` | `Spine.M02.CriticalAdmission` | The ball and Lipschitz bounds now follow by ordered multiplication, distributivity and the strict response bound. Linarith disappeared from the caller’s import closure. [Gauge proofs](../../Spine/M02/CriticalAdmission.lean) |
| `!=!` | `Mathlib.Tactic.Positivity` | `Spine.M02.CriticalAdmission` | The proof constructs the sign of each factor from its defining inequality. Positivity disappeared from the caller’s import closure. [Gauge proofs](../../Spine/M02/CriticalAdmission.lean) |
| `!=!` | `Mathlib.Tactic.FinCases` | `StrongMeasuremanGaussianModes`, `StrongMeasuremanGaussianDecay` | A project proof covers both polarization indices. Extensionality of the three frequency coordinates proves injectivity in the Gaussian summability bound. The coordinate lemmas compile in isolation. Both applications still load the tactic module transitively. [Coordinate proofs](../../B-Tier-Major-Major/GaussianCoordinates.lean) |
| `!=!` | `Mathlib.Tactic.Module` | `Spine.Bridges.PhysicalGraph`, `Spine.Bridges.M4_3` | Both proofs use the same midpoint identity for a biadditive map. The algebraic proof compiles with Lean alone. The real graph callers still load the tactic module transitively. [Native identity](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/BilinearMidpoint.lean) · [Real specialization](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/PhysicalGraph.lean) |

Both topology names have zero direct callers. The field proofs still use Mathlib’s compact-open topology, `UniformOnFun`, and the function-series majorant. The QFB override keeps the original module names and theorem signatures. The six versioned copies of each original QFB file retain their source blobs.

A separate Lean reimport found `CompactConvergence` absent from the full environment of `MeasuremanSmoothFields`. It still loads transitively in `StrongMeasuremanSynthesis`, and `UniformConvergence` still loads in the QFB endpoint. Nine declarations from these callers passed the axiom audit using only `propext`, `Classical.choice` and `Quot.sound`.


The active package has no direct callers left for `Mathlib.Analysis.Real.Pi.Bounds` or `Mathlib.Algebra.Order.Chebyshev`. Both remain reachable through other imports. The new `FourierScale` module imports `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` for the definition of π. This adds one direct site to the meter while retiring three `Pi.Bounds` sites. [Mathlib index](../../MATHLIB_IMPORTS.md) · [Fourier scale proof](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/FourierScale.lean)

The Stokes import environment still loads both tactic modules through `GGH`. Its before-and-after environments contain the same 2,168 Mathlib modules. The Fourier lattice check removed `Pi.Bounds` from that caller’s environment.

The four `Mathlib.Topology.Sequences` callers now use two arguments. Three select increasing visits to successively smaller neighborhoods of a compact cluster point. The natural-number selection compiles with Lean alone and uses only `Classical.choice`. The simultaneous-limit theorem still uses Mathlib’s countable-base and Hausdorff interfaces. The Stokes graph proof carries the closure of a dense product and of each fixed-trace slice through a continuous map. Fresh reimports found `Sequences` absent from the countable-extraction and local-blowup environments and still transitive in the Sobolev and Stokes graph environments. [Increasing selection](../../PriorityBase/CanonicalIdentities/Native/NativeTopology/IncreasingSelection.lean) · [Compact extraction](../../PriorityBase/CanonicalIdentities/Native/SingularClosure/CountableCompactExtraction.lean) · [Stokes coordinates](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/M4_5.lean)

At `SingularClosure.PeriodicFourierInjective`, the quotient proof separates a point from the image of each closed cube subset by the minimum torus distance. The quotient, descent of continuity and injectivity theorems retain their original types. The torus dependency chain still loads Mathlib’s Hausdorff module transitively. [Cube quotient proof](../../PriorityBase/CanonicalIdentities/Native/SingularClosure/PeriodicFourierInjective.lean)


`Spine.Bridges.SpectralTrace` and `StrongMeasuremanPhysicalForce` now share the time map `max 0 (min t T)`, including its values outside the window. The trace no longer calls Mathlib’s interval projection. Both callers use the same membership, identity and continuity proofs. A separate reimport still finds `Mathlib.Topology.Order.ProjIcc` in their transitive environments. [Time map](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/SpectralTrace.lean) · [Physical forcing](../../B-Tier-Major-Major/StrongMeasuremanPhysicalForce.lean)


The finite-front energy proofs both transfer a fact from `0 < t < T` to the right trace at zero. The shared proof restricts the open neighborhood `t < T` to positive times and applies the physical estimate there. The native caller still loads `Mathlib.Topology.Order.LeftRightNhds` through its dependencies. [Finite-front proofs](../../PriorityBase/CanonicalIdentities/Native/MethbokeAddon/WeakFouriermanB/LocalFront.lean)


Both direct `Mathlib.Topology.MetricSpace.Pseudo.Lemmas` callers have replacements. A single Hilbert-space proof compares squared distances with ε² for real and complex scalar fields. It supplies both the QFA restart trace and the QFB complex energy trace and removes the restart proof’s square-root step. In the blowup proof, a product neighborhood bounds the field and contradicts the existing local unboundedness theorem. Fresh reimports still find the metric module in both callers’ transitive environments. [Hilbert energy estimate](../../PriorityBase/CanonicalIdentities/Native/NativeTopology/HilbertTrace.lean) · [Blowup argument](../../PriorityBase/CanonicalIdentities/Native/MethbokeAddon/FeffermanFamily/LocalBlowup.lean)

## What remains open

`Mathlib` and `Mathlib.Tactic` each still have 16 direct project callers. The transitive list contains 8,312 Mathlib modules, 192 Batteries modules, 132 Aesop modules, 14 Qq modules, 13 Plausible modules, 13 ProofWidgets modules, 10 ImportGraph modules and 4 LeanSearchClient modules. These totals count loaded modules. Each module may provide multiple definitions, proofs or tactics. [Names and callers](direct-external.tsv) · [Full list](external-imports.tsv)

The probability layer is an example of a partial replacement. The countable full-probability argument now uses `NullIdeal.conull_forall_iff`, which builds with Lean alone. `StrongMeasuremanProbability` still interprets it using Mathlib’s measure type, countable subadditivity and probability complement law. The probability import stays open. The all-dimensional conditional assembly also has a native core for finite budgets and the seven-node implication. The concrete laws and public entrypoints still require their analytic foundations. [Null ideal](../../B-Tier-Major-Major/StrongMeasuremanNullSets.lean) · [Probability adapter](../../B-Tier-Major-Major/StrongMeasuremanProbability.lean) · [Conditional core](../../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/ConditionalCore.lean)

## Reproduce the lists and proofs

The inventory starts at the module names selected by all the Lake libraries of `PriorityBase/CanonicalIdentities`. It follows imports in the project and pinned dependencies using the Lean 4.33.0 header parser. The generator verifies each external source against its pinned Git blob. The Lean distribution supplies the toolchain modules. [Active package](../../PriorityBase/CanonicalIdentities/lakefile.toml) · [Manifest](../../PriorityBase/CanonicalIdentities/lake-manifest.json)

At `726246d`, all 21 libraries built together on Lean 4.33.0 (9,319 Lake jobs). A fresh import of ten declarations from the Fourier scale, radial moment, compact convergence, weak continuity and public endpoint modules reported only `propext`, `Classical.choice` and `Quot.sound`.

At `747f601`, the combined build passed for all 21 registered libraries (9,318 Lake jobs). A separate import audited 13 declarations, including the Stokes energy splitting, lattice summability, window admission and the finite-Gaussian equivalence. Each used at most `propext`, `Classical.choice` and `Quot.sound`.

Run these commands from the repository root with the pinned compiler on `PATH` and the manifest’s dependency checkouts available. Pass `--packages PATH` to use an existing directory of pinned checkouts in another worktree.

```sh
python3 ci/list_native_imports.py --check
python3 ci/native_only.py Spine.M01.AddSub Spine.M07.Readout StrongMeasuremanWindowCore \
  StrongMeasuremanNullSets MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.ConditionalCore
```

All five listed native modules pass isolated compilation. The same check on `StrongMeasuremanRegisteredTorus`, `StrongMeasuremanResolvedFieldTail`, and the all-dimensions `Main` and `ConditionalClosure` reports an external path to `Mathlib.MeasureTheory.Measure.Typeclasses.Probability` in each case. The generator refreshes the tables when run without `--check`. For a new `!=!`, record the retired caller and import in `replacements.tsv` after verifying the replacement proof, then regenerate. `--check` rejects a marked import that reappears in its caller. [Entrypoint check commands](../../ci/README.md#native-only-import-and-compilation-check)
