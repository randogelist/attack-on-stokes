/-!
# Canonical source anchors

The mirror keeps theorem declarations in their original files. These anchors
record where each merged branch came from and avoid duplicate declarations.
-/

import BTierLeanTreeMirror.Core

set_option autoImplicit false

namespace BTierLeanTreeMirror

structure SourceAnchor where
  path : String
  role : String

/-- Checkpoint_Major: native representation, geometry and lateral forks. -/
def majorSources : List SourceAnchor := [
  ⟨"B-Tier-Major/GGH.txt", "M4 -> M3 -> M1/M2 -> M5/M6 B-Tier derivation"⟩,
  ⟨"docs/UNFORCED.md", "public unforced M1--M8 statements"⟩,
  ⟨"PROJECT_GOAL.txt", "registered GGH regular-representation goal"⟩,
  ⟨"B-Tier-Major/ConstructiveConjecture.txt", "lateral M7 universal admission"⟩,
  ⟨"B-Tier-Major/EhrenfestObstruction.txt", "lateral M8 obstruction law and witness"⟩,
  ⟨"B-Tier-Major/FDSN.txt", "separate forced M9/M10 branch"⟩,
  ⟨"Spine", "implementation spine and abstract bridge packages"⟩,
  ⟨"LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges",
    "native bridge candidates and historical work evidence"⟩
]

/-- Checkpoint_Mejor: deterministic and probabilistic analytical supply. -/
def mejorSources : List SourceAnchor := [
  ⟨"B-Tier-Mejor/QFB.txt", "same-path smooth-tail and restart supply"⟩,
  ⟨"B-Tier-Mejor/Domain-Equivalence.txt", "optional bidirectional domain transfer"⟩,
  ⟨"B-Tier-Mejor/Weak_Fourierman_B.txt", "same-trajectory Fourier budget supply"⟩,
  ⟨"B-Tier-Mejor/measureman_B.txt", "changing-law Measureman statement; not fixed-law MMSM"⟩,
  ⟨"B-Tier-Mejor/MeasuremanO5FixedLaw.lean", "fixed-law candidate interfaces"⟩,
  ⟨"B-Tier-Mejor/MeasuremanEuclideanNativeEvent.lean", "whole-space native event supply"⟩,
  ⟨"B-Tier-Mejor/MeasuremanGaussian.lean", "Gaussian event and null-set support"⟩,
  ⟨"B-Tier-Mejor/MeasuremanTorus.lean", "periodic Measureman support"⟩
]

/-- Checkpoint_Major_Major: selected models, windows, action and first T3 cell. -/
def majorMajorSources : List SourceAnchor := [
  ⟨"B-Tier-Major-Major/README.md", "21-node paper tree and seven-endpoint spine"⟩,
  ⟨"B-Tier-Major-Major/Strong_measureman.txt", "failure split, routes and 3D derivation"⟩,
  ⟨"B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean", "selected periodic fixed law"⟩,
  ⟨"B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean", "selected exact witness family"⟩,
  ⟨"B-Tier-Major-Major/StrongMeasuremanWindows.lean", "window quotient and restriction"⟩,
  ⟨"B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean", "finite-budget identities"⟩,
  ⟨"B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean", "registered T3 trace event"⟩,
  ⟨"B-Tier-Major-Major/StrongMeasuremanAction.lean", "action-side probability identities"⟩,
  ⟨"B-Tier-Major-Major/T3_GlobalRealization.md", "finite-to-global realization contract"⟩,
  ⟨"B-Tier-Major-Major/stage_0", "common objects"⟩,
  ⟨"B-Tier-Major-Major/stage_1", "fixed law, Stokes, soundness and cutoff inputs"⟩,
  ⟨"B-Tier-Major-Major/stage_2", "realization, mass, geometry and transfer inputs"⟩,
  ⟨"B-Tier-Major-Major/stage_3", "window and lift assemblies"⟩,
  ⟨"B-Tier-Major-Major/stage_4", "physical assembly"⟩,
  ⟨"B-Tier-Major-Major/stage_5", "frontier"⟩,
  ⟨"B-Tier-Major-Major/stage_6", "sparse exceptions"⟩
]

/-- Existing all-dimensional conditional Lean assembly retained as source truth. -/
def allDimensionalSources : List SourceAnchor := [
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/Main.lean", "existing seven-endpoint entry point"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/ConditionalClosure.lean",
    "conditional E0--E6 closure"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/ConditionalCore.lean",
    "case index and route assembly"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMObjects.lean",
    "model, frontier and full-of-null-gap"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMSections.lean",
    "finite section exhaustion"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMWindowMass.lean",
    "mass of all windows"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMWindowRoute.lean",
    "window route"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMActionRoute.lean",
    "action route"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMFrontier.lean",
    "all-dimensional route selection"⟩,
  ⟨"MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMExceptions.lean",
    "two null exceptional sets"⟩,
  ⟨"endpoints/STRONG_MEASUREMAN_THEOREMS.md", "registered T3/R3 status and evidence scope"⟩,
  ⟨"endpoints/MAIN_FRONTIER.json", "project-level endpoint graph"⟩
]

def allSourceAnchors : List SourceAnchor :=
  majorSources ++ mejorSources ++ majorMajorSources ++ allDimensionalSources

end BTierLeanTreeMirror
