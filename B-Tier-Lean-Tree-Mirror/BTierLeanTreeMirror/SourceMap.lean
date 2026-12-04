import BTierLeanTreeMirror.Core

/-!
# Canonical source anchors after consolidation

The former top-level B-Tier folders are incorporated below this package.  The
all-dimensional E0--E6 logic is manually merged into `BTierLeanTreeMirror.MMSM`.
Exact older source trees remain available under `Sources`, `Derivations`, and
`History` for static provenance; they are no longer parallel top-level goals.
-/

set_option autoImplicit false

namespace BTierLeanTreeMirror

structure SourceAnchor where
  path : String
  role : String

/-- Native representation derivations and the M7/M8/forced side branches. -/
def majorSources : List SourceAnchor := [
  ⟨"B-Tier-Lean-Tree-Mirror/Derivations/NativeRepresentation/GGH.txt",
    "M4 -> M3 -> M1/M2 -> M5/M6 B-Tier derivation"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Derivations/NativeRepresentation/ConstructiveConjecture.txt",
    "lateral M7 universal admission"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Derivations/NativeRepresentation/EhrenfestObstruction.txt",
    "lateral M8 obstruction law and witness"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Derivations/NativeRepresentation/FDSN.txt",
    "separate forced M9/M10 branch"⟩,
  ⟨"Spine", "canonical implementation spine and bridge packages"⟩
]

/-- Deterministic and probabilistic analytical supply formerly in B-Tier-Mejor. -/
def mejorSources : List SourceAnchor := [
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/QFB.txt",
    "same-path smooth-tail and restart supply"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/Domain-Equivalence.txt",
    "optional bidirectional domain transfer"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/Weak_Fourierman_B.txt",
    "same-trajectory Fourier budget supply"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/measureman_B.txt",
    "changing-law Measureman statement; not fixed-law MMSM"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/MeasuremanO5FixedLaw.lean",
    "fixed-law candidate interfaces"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/DeterministicSupply/MeasuremanEuclideanNativeEvent.lean",
    "whole-space native event supply"⟩
]

/-- Selected periodic model, window realization and first T3 cell. -/
def selectedTorusSources : List SourceAnchor := [
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/Strong_measureman.txt",
    "failure split, routes and 3D derivation"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/StrongMeasuremanFixedLaw.lean",
    "selected periodic fixed law"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/StrongMeasuremanPhysicalFamily.lean",
    "selected exact witness family"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/StrongMeasuremanWindows.lean",
    "window quotient and restriction"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/StrongMeasuremanFiniteSections.lean",
    "finite-budget identities"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/Sources/SelectedTorus3/StrongMeasuremanRegisteredTorus.lean",
    "registered T3 trace event"⟩
]

/-- Manually merged all-dimensional logical tree. -/
def canonicalMMSMSources : List SourceAnchor := [
  ⟨"B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Core.lean",
    "common model, frontier and null-gap transfer"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Windows.lean",
    "finite sections, window mass and window route"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Actions.lean",
    "fixed-law action route"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Frontier.lean",
    "per-cell and all-dimensional assembly with null exceptions"⟩,
  ⟨"B-Tier-Lean-Tree-Mirror/History/AllDimensionsOriginal",
    "read-only exact pre-merge source tree"⟩,
  ⟨"endpoints/STRONG_MEASUREMAN_THEOREMS.md",
    "registered T3/R3 status and evidence scope"⟩
]

def allSourceAnchors : List SourceAnchor :=
  majorSources ++ mejorSources ++ selectedTorusSources ++ canonicalMMSMSources

end BTierLeanTreeMirror
