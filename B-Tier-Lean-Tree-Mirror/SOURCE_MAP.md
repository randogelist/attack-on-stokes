# Manual B-Tier Source Merge

The mirror keeps one declaration site for each existing theorem. This table
records how the formerly separate B-Tier chains are assigned to the final
MMSM tree.

## Source roots inspected

| Source root | Role after reparse |
|---|---|
| `B-Tier-Major/` | Native GGH trunk, M5/M6 geometry, M7/M8 fork, forced branch |
| `B-Tier-Mejor/` | QFB, Fourierman, domain transfer, Gaussian and probability supplies |
| `B-Tier-Major-Major/` | Selected fixed-law T3 model, windows, action identities, 21 nodes |
| `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/` | Existing conditional E0--E6 Lean assembly |
| `Spine/` and `LeanCutout/.../Spine/Bridges/` | Implementation contracts and native bridge candidates |
| `endpoints/` | Statements, registers, dependency graphs, and evidence scopes |

## Final assignment

| Mirror node | Mathematical role | Canonical B-Tier sources |
|---|---|---|
| F0 common objects | `(d, Ω, ν)`, native/measured cores, fixed law, events | `B-Tier-Major-Major/stage_0`, `StrongMeasuremanFixedLaw.lean`, `StrongMeasuremanTraceMeasurability.lean`, all-dimensional E0 |
| F1 M4 | Critical Stokes graph and coordinates | `B-Tier-Major/GGH.txt`, `docs/UNFORCED.md`, M4 bridge sources, all-dimensional node 02 |
| F2 M3 | Exact ordinary NSE readout | `B-Tier-Major/GGH.txt`, M3 bridge sources, `StrongMeasuremanPhysicalFamily.lean`, node 03 |
| F3 M1/M2 | Representation of the already-regular domain and equal-readout quotient | `PROJECT_GOAL.txt`, `B-Tier-Major/GGH.txt`, `NativeRepresentation.lean`, `NativeRetraction.lean`, node 10 |
| F4 globalization | Restrictions and selected compatible global witness | `StrongMeasuremanWindows.lean`, `StrongMeasuremanPhysicalFamily.lean`, `StrongMeasuremanPhysicalSelection.lean`, `T3_GlobalRealization.md`, nodes 05--07 |
| geometric rib | M5 local tangent structure and M6 density/frontier geometry | `docs/UNFORCED.md`, M5/M6 bridge sources, node 11 |
| window sections | Strict finite charts and budget exhaustion | `StrongMeasuremanFiniteSections.lean`, `StrongMeasuremanWindowSets.lean`, all-dimensional E1, node 04 |
| window mass | Full mass on every finite horizon | `StrongMeasuremanWindows.lean`, all-dimensional E2, node 08 |
| window assembly | All-window mass plus selected realization | all-dimensional E3, `Strong_measureman.txt` section 9, node 09 |
| physical criterion | Cutoff action detects finite lifespan | `B-Tier-Mejor/QFB.txt`, `StrongMeasuremanAction.lean`, `StrongMeasuremanCutoffStability.lean`, node 12 |
| fixed-law estimate | Tail/tightness under one prescribed law | `StrongMeasuremanFixedLaw.lean`, `StrongMeasuremanGaussianSmallSector.lean`, `T3_ConditionalCertificateMass.txt`, node 13 |
| regular-trace lift | Null or empty gap between regular traces and selected GGH traces | `StrongMeasuremanPhysicalFamily.lean`, `StrongMeasuremanRegisteredTorus.lean`, `T3_FiniteWindowLift.txt`, node 14 |
| action assembly | Physical defect plus representation defect vanish | all-dimensional E4, `StrongMeasuremanFiniteSections.lean`, node 15 |
| per-cell Frontier | Soundness and probability one from either route | all-dimensional E5 and `dependencies/MMFrontier.lean`, node 16 |
| universal MMSM | Every `d ≥ 2`, both domains, every positive viscosity | `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/Main.lean`, `ConditionalClosure.lean` |
| exceptions | Physical nonregularity and representation gap are null | all-dimensional E6, `StrongMeasuremanNullSets.lean`, node 17 |

## Checkpoint_Mejor split

The reparse does not treat every Mejor result as the same kind of input.

| Mejor chain | Placement |
|---|---|
| `QFB.txt` | Same-trajectory tail/restart support for the action criterion |
| `Weak_Fourierman_B.txt` | Same-trajectory finite-budget continuation support |
| `Domain-Equivalence.txt` | Optional cell-construction/transfer mechanism |
| `measureman_B.txt` | Changing-law asymptotic; supplemental only |
| `MeasuremanO5FixedLaw.lean` and fixed-law Strong Measureman files | Candidate fixed-law interfaces consumed by MMSM |
| Euclidean Measureman files | Whole-space law, event, energy, evolution and probability supplies; each exact scope remains separate |

A changing family of equivalent laws does not establish probability one under
one prescribed law. The mirror therefore gives `fixedLawActionEstimate` its own
load-bearing field.

## T3 specialization

The selected periodic three-dimensional family is retained as the first cell,
not as the universal theorem. Its source cluster is:

```text
StrongMeasuremanFixedLaw.lean
StrongMeasuremanFullSupport.lean
StrongMeasuremanFixedTrace.lean
StrongMeasuremanPhysicalFamily.lean
StrongMeasuremanPhysicalSelection.lean
StrongMeasuremanPhysicalWindowLaw.lean
StrongMeasuremanWindows.lean
StrongMeasuremanFiniteSections.lean
StrongMeasuremanRegisteredTorus.lean
StrongMeasuremanAction.lean
```

Historical theorem registers indicate substantial T3 selected-model closure,
but the mirror does not transfer those receipts to new source or to other
matrix cells. The fixed-law upper budget-tail obligation and the universal
all-dimensional assembly remain classified by their current exact sources.

## Lateral assignment

| Chain | Final placement |
|---|---|
| `ConstructiveConjecture.txt` | M7, stronger than MMSM; may make exceptions empty |
| `EhrenfestObstruction.txt` | M8/DU/EH, compatible with MMSM if exceptional set is null |
| `FDSN.txt` | Separate forced M9/M10 branch |
| M11 threshold files | Optional structural comparison |
| directed-transfer files | Optional provider transport, not a definition of Frontier |

## Duplicate handling

The following rule was used throughout the merge:

1. keep the original theorem declaration as canonical;
2. put only its role and dependency in this mirror;
3. never paste an existing declaration into a second namespace merely to make
   the directory look complete;
4. keep B-Tier statements, native obligations, and evidence status distinct.

This produces one final Lean goal tree without changing the existing public
indices or pretending that source organization is proof closure.
