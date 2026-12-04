# Source and path map

The consolidation preserves every former B-Tier tree while giving the live
MMSM logic one canonical module path.

## Retired top-level roots

| Former path | Incorporated path |
|---|---|
| `B-Tier-Major/` | `B-Tier-Lean-Tree-Mirror/Derivations/NativeRepresentation/` |
| `B-Tier-Mejor/` | `B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/` |
| `B-Tier-Major-Major/` | `B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/` |
| `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/` | manually merged under `BTierLeanTreeMirror/MMSM/`; exact former tree retained at `History/AllDimensionsOriginal/` |

## Manual E0–E6 merge

| Former logical files | Canonical module |
|---|---|
| `dependencies/ConditionalCore.lean`, `dependencies/MMObjects.lean` | `BTierLeanTreeMirror/MMSM/Core.lean` |
| `E1_Sections/FiniteTraceCore.lean`, `dependencies/MMSections.lean`, `dependencies/MMWindowMass.lean`, `dependencies/MMWindowRoute.lean` | `BTierLeanTreeMirror/MMSM/Windows.lean` |
| `dependencies/MMActionRoute.lean` | `BTierLeanTreeMirror/MMSM/Actions.lean` |
| `dependencies/MMFrontier.lean`, `E6_Exceptions/TraceExceptions.lean`, `dependencies/MMExceptions.lean`, `ConditionalClosure.lean` | `BTierLeanTreeMirror/MMSM/Frontier.lean` |
| `Main.lean` | `BTierLeanTreeMirror/MMSM.lean` and package root `BTierLeanTreeMirror.lean` |

The canonical modules do not import the historical all-dimensional package.
They retain only the trace-level contracts needed by the MMSM frontier.

## Native and analytical anchors

| Canonical role | Incorporated source examples |
|---|---|
| M4 → M3 → M1/M2 | `Derivations/NativeRepresentation/GGH.txt`, `Spine/` |
| fixed periodic law | `Sources/SelectedTorus3/StrongMeasuremanFixedLaw.lean` |
| exact selected family | `Sources/SelectedTorus3/StrongMeasuremanPhysicalFamily.lean` |
| horizon restrictions | `Sources/SelectedTorus3/StrongMeasuremanWindows.lean` |
| finite budget identity | `Sources/SelectedTorus3/StrongMeasuremanFiniteSections.lean` |
| T3 registered event | `Sources/SelectedTorus3/StrongMeasuremanRegisteredTorus.lean` |
| QFB and continuation | `Sources/DeterministicSupply/QFB.txt` and continuation modules |
| Fourier budget | `Sources/DeterministicSupply/Weak_Fourierman_B.txt` |
| fixed-law candidates | `Sources/DeterministicSupply/MeasuremanO5FixedLaw.lean` |
| Euclidean event | `Sources/DeterministicSupply/MeasuremanEuclideanNativeEvent.lean` |

## Evidence boundary

A moved file keeps its historical evidence scope.  Reorganization, import
preparation and a conditional assembler do not create a new work pass or final
certification for the moved source.
