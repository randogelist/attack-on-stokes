import FrontierArchive.MazurThree.Collatz
import FrontierArchive.MazurThree.OurMathematics

/-!
# File 3 of 3: the equivalence and the literature input

THE MAIN STATEMENT IS THE FIRST THEOREM BELOW.

The explicit-premise theorem introduces no project axiom:
  MazurPredecessorDensity -> (FrontierA <-> ordinary Collatz).

Further equivalent formulations follow. The one external literature axiom
is declared visibly near the end, after the explicit-premise mathematics.
Its literature-bound theorem is audited separately by name in the same file.
The axiom asserts the fixed-target predecessor-density theorem, not Frontier A.
The underlying external Mazur proof is not imported into this package.

The imports above bring in exactly the other two supplied Lean files.
-/

namespace CollatzEquivalence

/-- Main explicit-premise theorem, with the ordinary Collatz target from file 1
and the actual Frontier A predicate from file 2. -/
theorem FRONTIER_A_IFF_COLLATZ
    (hMazur : OurMathematics.MazurPredecessorDensity) :
    OurMathematics.FrontierA ↔ CollatzProblem.Conjecture := by
  constructor
  · intro hFrontier
    exact CollatzZeroDensityCore.ACTUAL_FRONTIER_MAZUR_ZERO_DENSITY_CLOSURE
      hFrontier hMazur
  · exact CollatzActualProfile.ACTUAL_FRONTIER_OF_COLLATZ

end CollatzEquivalence

/-! SOURCE BLOCK: DevelopedEquivalence.lean -/
section Source_DevelopedEquivalence_lean

set_option autoImplicit false

/-!
# Developed Frontier A / predecessor-density equivalences

This module imports no literature axiom.  The full predecessor-density
statement occurs only as an explicit argument.  The exact conjunction theorem
uses the weaker statement needed in the contradiction: eventual positive
harmonic mass for eligible *bad* targets.  Collatz implies that restricted
statement vacuously; no converse from Collatz to full predecessor density is
claimed.

The finite basin estimate, the harmonic-density transfer, and the actual
failure profile are inherited proved theorems.  ActualFrontier itself remains
an input in the forward closure.
-/

noncomputable section

namespace CollatzDevelopedEquivalence

open CollatzBrutalChain CollatzHypothesisDischarge CollatzActualProfile
open CollatzDirectBasin CollatzHardFrontier CollatzZeroDensityCore

/-- The precise restricted harmonic-positivity statement used by closure.
The constants may depend on the hypothetical bad target c. -/
def BadTargetHarmonicPositivity : Prop :=
  ∀ c : ℕ, Bad c → c % 3 ≠ 0 →
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N

/-- Zero lower harmonic density for every fixed bad predecessor basin. -/
def AllBadBasinsLowerLogDensityZero : Prop :=
  ∀ c : ℕ, Bad c → BasinLowerLogDensityZero c

/-- Full natural predecessor density supplies the restricted harmonic input
through the proved finite Abel transfer. -/
theorem MAZUR_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY
    (hMazur : ActualPredecessorDensity) : BadTargetHarmonicPositivity := by
  intro c hc hc3
  exact BASIN_POSITIVE_HARMONIC_GAP (hMazur c hc.1 hc3)

/-- Under Collatz there are no bad targets, so the restricted premise holds. -/
theorem COLLATZ_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY
    (hCollatz : Collatz) : BadTargetHarmonicPositivity := by
  intro c hc _hc3
  exact False.elim (hc.2 (hCollatz c hc.1))

/-- The finite basin estimate makes each fixed bad basin cofinally small. -/
theorem FRONTIER_IMPLIES_ALL_BAD_BASINS_LOWER_LOG_DENSITY_ZERO
    (hFrontier : ActualFrontier) : AllBadBasinsLowerLogDensityZero := by
  intro c hc
  exact ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO hc hFrontier

/-- Local zero density and restricted harmonic positivity already close the
argument; full natural predecessor density is more than this step needs. -/
theorem BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IMPLIES_COLLATZ
    (hZero : AllBadBasinsLowerLogDensityZero)
    (hPositive : BadTargetHarmonicPositivity) : Collatz := by
  classical
  by_contra hNotCollatz
  rcases NOT_COLLATZ_HAS_BAD hNotCollatz with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  rcases hPositive c hc hc3 with ⟨η, hη, N₀, hLower⟩
  rcases hZero c hc η hη N₀ with ⟨N, hN, hSmall⟩
  exact (not_lt_of_ge (hLower N hN)) hSmall

/-- Frontier A plus the restricted harmonic input implies ordinary Collatz. -/
theorem FRONTIER_AND_BAD_TARGET_HARMONIC_POSITIVITY_IMPLIES_COLLATZ
    (hFrontier : ActualFrontier)
    (hPositive : BadTargetHarmonicPositivity) : Collatz := by
  exact BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IMPLIES_COLLATZ
    (FRONTIER_IMPLIES_ALL_BAD_BASINS_LOWER_LOG_DENSITY_ZERO hFrontier) hPositive

/-- Exact conjunction equivalence, without a research or literature axiom.
The positivity condition is restricted to bad targets, not full Mazur. -/
theorem FRONTIER_AND_BAD_TARGET_HARMONIC_POSITIVITY_IFF_COLLATZ :
    (ActualFrontier ∧ BadTargetHarmonicPositivity) ↔ Collatz := by
  constructor
  · intro h
    exact FRONTIER_AND_BAD_TARGET_HARMONIC_POSITIVITY_IMPLIES_COLLATZ h.1 h.2
  · intro hCollatz
    exact ⟨ACTUAL_FRONTIER_OF_COLLATZ hCollatz,
      COLLATZ_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY hCollatz⟩

/-- The corresponding exact local-basin conjunction equivalence. -/
theorem BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IFF_COLLATZ :
    (AllBadBasinsLowerLogDensityZero ∧ BadTargetHarmonicPositivity) ↔ Collatz := by
  constructor
  · intro h
    exact BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IMPLIES_COLLATZ h.1 h.2
  · intro hCollatz
    exact ⟨FRONTIER_IMPLIES_ALL_BAD_BASINS_LOWER_LOG_DENSITY_ZERO
      (ACTUAL_FRONTIER_OF_COLLATZ hCollatz),
      COLLATZ_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY hCollatz⟩

/-- Public six-step proof with both open/literature inputs visible.
The finite-window arithmetic is supplied by the proved zero-density core. -/
theorem SIX_STEP_FRONTIER_MAZUR_CLOSURE
    (hFrontier : ActualFrontier)
    (hMazur : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNotCollatz
  -- 1. A failure of ordinary Collatz supplies an actual bad source.
  rcases NOT_COLLATZ_HAS_BAD hNotCollatz with ⟨n, hn⟩
  -- 2. Its bad orbit supplies a fixed target eligible for the density input.
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  -- 3. Apply full predecessor density only to this one fixed target.
  have hDensity : DaggerMazur.PosLowerDensity (Predecessor c) :=
    hMazur c hc.1 hc3
  -- 4. Early-source localization and the finite basin terminal bound,
  --    followed by Frontier A, give zero lower basin harmonic density.
  have hZero : BasinLowerLogDensityZero c :=
    ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO hc hFrontier
  -- 5. Finite Abel summation transfers lower counting density to a gap.
  rcases BASIN_POSITIVE_HARMONIC_GAP hDensity with ⟨η, hη, N₀, hLower⟩
  -- 6. Take one cofinal Frontier cutoff beyond that same gap threshold.
  rcases hZero η hη N₀ with ⟨N, hN, hSmall⟩
  exact (not_lt_of_ge (hLower N hN)) hSmall

/-- Correct full-Mazur formulation: under the explicit predecessor-density
input, Frontier A is equivalent to ordinary Collatz. -/
theorem MAZUR_IMPLIES_FRONTIER_IFF_COLLATZ
    (hMazur : ActualPredecessorDensity) : ActualFrontier ↔ Collatz := by
  constructor
  · intro hFrontier
    exact SIX_STEP_FRONTIER_MAZUR_CLOSURE hFrontier hMazur
  · exact ACTUAL_FRONTIER_OF_COLLATZ

/-- The countable dyadic goals use one common source cutoff for all layers. -/
theorem MAZUR_IMPLIES_HARD_FRONTIER_IFF_COLLATZ
    (hMazur : ActualPredecessorDensity) : HardFrontier ↔ Collatz := by
  constructor
  · intro hHard
    exact SIX_STEP_FRONTIER_MAZUR_CLOSURE
      (ACTUAL_FRONTIER_IFF_DYADIC_TARGET.2 hHard) hMazur
  · intro hCollatz
    exact ACTUAL_FRONTIER_IFF_DYADIC_TARGET.1 (ACTUAL_FRONTIER_OF_COLLATZ hCollatz)

/-- Under full Mazur, the local zero-density property is another equivalent
form of the same endpoint. -/
theorem MAZUR_IMPLIES_BAD_BASIN_ZERO_IFF_COLLATZ
    (hMazur : ActualPredecessorDensity) :
    AllBadBasinsLowerLogDensityZero ↔ Collatz := by
  constructor
  · intro hZero
    exact BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IMPLIES_COLLATZ hZero
      (MAZUR_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY hMazur)
  · intro hCollatz
    exact FRONTIER_IMPLIES_ALL_BAD_BASINS_LOWER_LOG_DENSITY_ZERO
      (ACTUAL_FRONTIER_OF_COLLATZ hCollatz)

theorem MAZUR_IMPLIES_FRONTIER_IFF_BAD_BASIN_ZERO
    (hMazur : ActualPredecessorDensity) :
    ActualFrontier ↔ AllBadBasinsLowerLogDensityZero := by
  constructor
  · exact FRONTIER_IMPLIES_ALL_BAD_BASINS_LOWER_LOG_DENSITY_ZERO
  · intro hZero
    exact ACTUAL_FRONTIER_OF_COLLATZ
      ((MAZUR_IMPLIES_BAD_BASIN_ZERO_IFF_COLLATZ hMazur).1 hZero)

/-- Under Mazur a counterexample is equivalent to an eventual positive floor
for the maximum layer mass.  The cutoff and floor are fixed across all N. -/
theorem MAZUR_IMPLIES_NOT_COLLATZ_IFF_EVENTUAL_POSITIVE_LAYER_FLOOR
    (hMazur : ActualPredecessorDensity) :
    ¬ Collatz ↔ EventualPositiveLayerFloor := by
  constructor
  · intro hNotCollatz
    rcases COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR hMazur hNotCollatz with
      ⟨δ, hδ, N₀, hFloor⟩
    refine ⟨δ, hδ, N₀, ?_⟩
    intro N hN
    exact le_of_lt (hFloor N hN)
  · intro hFloor hCollatz
    exact (ACTUAL_FRONTIER_IFF_NO_POSITIVE_FLOOR.1
      (ACTUAL_FRONTIER_OF_COLLATZ hCollatz)) hFloor

/-- Collatz gives the stronger pointwise zero-profile conclusion. -/
theorem COLLATZ_IMPLIES_LAYER_MAX_ZERO
    (hCollatz : Collatz) : ∀ N : ℕ, layerMax N = 0 := by
  have hBadEq : Bad = (fun _ : ℕ => False) := by
    funext n
    apply propext
    constructor
    · intro hn
      exact hn.2 (hCollatz n hn.1)
    · intro hn
      exact False.elim hn
  intro N
  have hBadZero : actualBadMass N = 0 := by
    unfold actualBadMass
    rw [hBadEq]
    exact DaggerMazur.density_false (N + 1)
  apply le_antisymm
  · have hBound := LAYER_MAX_LE_BAD N
    rw [hBadZero] at hBound
    exact hBound
  · exact LAYER_MAX_NONNEG N

/-- Pointwise zero maximum layer mass implies Frontier A directly. -/
theorem LAYER_MAX_ZERO_IMPLIES_FRONTIER
    (hZero : ∀ N : ℕ, layerMax N = 0) : ActualFrontier := by
  intro ε hε N₀
  refine ⟨N₀, le_refl _, ?_⟩
  rw [hZero N₀]
  exact hε

theorem MAZUR_IMPLIES_LAYER_MAX_ZERO_IFF_COLLATZ
    (hMazur : ActualPredecessorDensity) :
    (∀ N : ℕ, layerMax N = 0) ↔ Collatz := by
  constructor
  · intro hZero
    exact SIX_STEP_FRONTIER_MAZUR_CLOSURE
      (LAYER_MAX_ZERO_IMPLIES_FRONTIER hZero) hMazur
  · exact COLLATZ_IMPLIES_LAYER_MAX_ZERO

end CollatzDevelopedEquivalence

end

end Source_DevelopedEquivalence_lean

/-! SOURCE BLOCK: LiteratureAnchor.lean -/
section Source_LiteratureAnchor_lean

set_option autoImplicit false

/-!
External-literature binding, excluded from the explicit-premise theorem dependencies.

Lech Mazur, Positive Lower Density of Collatz Predecessors,
manuscript v1.0, 2026-09-06, Theorem 1.1.
https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/

The author's public interface states positive lower natural density of
distinct positive predecessors below X for each fixed c > 0 with 3 not
dividing c, under the ordinary map and zero-or-more steps. This matches
ActualPredecessorDensity at the mathematical level. Constants depend on c.

This module does not import the external implementation. The following
declaration is an explicit external assumption, not a local derivation.
The explicit-premise theorems above do not depend on this declaration.
The audit at the end reports both classes of theorem separately by name.
-/

namespace CollatzDevelopedLiterature

axiom MAZUR_PREDECESSOR_DENSITY :
  CollatzHypothesisDischarge.ActualPredecessorDensity

theorem FRONTIER_A_IFF_COLLATZ :
    CollatzActualProfile.ActualFrontier ↔ CollatzBrutalChain.Collatz :=
  CollatzDevelopedEquivalence.MAZUR_IMPLIES_FRONTIER_IFF_COLLATZ
    MAZUR_PREDECESSOR_DENSITY

theorem HARD_FRONTIER_IFF_COLLATZ :
    CollatzHardFrontier.HardFrontier ↔ CollatzBrutalChain.Collatz :=
  CollatzDevelopedEquivalence.MAZUR_IMPLIES_HARD_FRONTIER_IFF_COLLATZ
    MAZUR_PREDECESSOR_DENSITY

theorem FRONTIER_A_IMPLIES_COLLATZ
    (hFrontier : CollatzActualProfile.ActualFrontier) :
    CollatzBrutalChain.Collatz :=
  FRONTIER_A_IFF_COLLATZ.mp hFrontier

end CollatzDevelopedLiterature

end Source_LiteratureAnchor_lean

namespace CollatzEquivalence

/-- Literature-bound form: its dependency report includes exactly the named
Mazur input in addition to standard Lean foundations. -/
theorem FRONTIER_A_IFF_COLLATZ_USING_MAZUR :
    OurMathematics.FrontierA ↔ CollatzProblem.Conjecture :=
  FRONTIER_A_IFF_COLLATZ CollatzDevelopedLiterature.MAZUR_PREDECESSOR_DENSITY

end CollatzEquivalence

/-! Public statement and dependency audit. -/

#check CollatzEquivalence.FRONTIER_A_IFF_COLLATZ
#print axioms CollatzEquivalence.FRONTIER_A_IFF_COLLATZ

#check CollatzActualProfile.STEP_EQ
#print axioms CollatzActualProfile.STEP_EQ

#check CollatzActualProfile.ITER_EQ
#print axioms CollatzActualProfile.ITER_EQ

#check CollatzActualProfile.BAD_IFF_EXISTS_FAILURE_LAYER
#print axioms CollatzActualProfile.BAD_IFF_EXISTS_FAILURE_LAYER

#check CollatzActualProfile.FAILURE_LAYER_UNIQUE
#print axioms CollatzActualProfile.FAILURE_LAYER_UNIQUE

#check CollatzActualProfile.BAD_IFF_ABSORBED_CUTOFF
#print axioms CollatzActualProfile.BAD_IFF_ABSORBED_CUTOFF

#check CollatzActualProfile.ACTUAL_BAD_MASS_EQ_LAYER_SUM
#print axioms CollatzActualProfile.ACTUAL_BAD_MASS_EQ_LAYER_SUM

#check CollatzDirectBasin.BASIN_EARLY_SIZE_BOUND
#print axioms CollatzDirectBasin.BASIN_EARLY_SIZE_BOUND

#check CollatzDirectBasin.DIRECT_BASIN_TERMINAL_BOUND
#print axioms CollatzDirectBasin.DIRECT_BASIN_TERMINAL_BOUND

#check DaggerMazur.harmonic_lower_with_constant
#print axioms DaggerMazur.harmonic_lower_with_constant

#check DaggerMazur.positive_harmonic_lower
#print axioms DaggerMazur.positive_harmonic_lower

#check CollatzZeroDensityCore.ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO
#print axioms CollatzZeroDensityCore.ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO

#check CollatzHardFrontier.ACTUAL_FRONTIER_IFF_DYADIC_TARGET
#print axioms CollatzHardFrontier.ACTUAL_FRONTIER_IFF_DYADIC_TARGET

#check CollatzHardFrontier.ACTUAL_FRONTIER_IFF_NO_POSITIVE_FLOOR
#print axioms CollatzHardFrontier.ACTUAL_FRONTIER_IFF_NO_POSITIVE_FLOOR

#check CollatzHardFrontier.SOUND_MAJORANT_DISCHARGES_FRONTIER
#print axioms CollatzHardFrontier.SOUND_MAJORANT_DISCHARGES_FRONTIER

#check CollatzHardFrontier.SEPARATE_COFINAL_ZERO_DOES_NOT_GIVE_COMMON_SMALLNESS
#print axioms CollatzHardFrontier.SEPARATE_COFINAL_ZERO_DOES_NOT_GIVE_COMMON_SMALLNESS

#check CollatzDevelopedEquivalence.MAZUR_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY
#print axioms CollatzDevelopedEquivalence.MAZUR_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY

#check CollatzDevelopedEquivalence.COLLATZ_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY
#print axioms CollatzDevelopedEquivalence.COLLATZ_IMPLIES_BAD_TARGET_HARMONIC_POSITIVITY

#check CollatzDevelopedEquivalence.FRONTIER_IMPLIES_ALL_BAD_BASINS_LOWER_LOG_DENSITY_ZERO
#print axioms CollatzDevelopedEquivalence.FRONTIER_IMPLIES_ALL_BAD_BASINS_LOWER_LOG_DENSITY_ZERO

#check CollatzDevelopedEquivalence.BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IMPLIES_COLLATZ
#print axioms CollatzDevelopedEquivalence.BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IMPLIES_COLLATZ

#check CollatzDevelopedEquivalence.FRONTIER_AND_BAD_TARGET_HARMONIC_POSITIVITY_IMPLIES_COLLATZ
#print axioms CollatzDevelopedEquivalence.FRONTIER_AND_BAD_TARGET_HARMONIC_POSITIVITY_IMPLIES_COLLATZ

#check CollatzDevelopedEquivalence.FRONTIER_AND_BAD_TARGET_HARMONIC_POSITIVITY_IFF_COLLATZ
#print axioms CollatzDevelopedEquivalence.FRONTIER_AND_BAD_TARGET_HARMONIC_POSITIVITY_IFF_COLLATZ

#check CollatzDevelopedEquivalence.BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IFF_COLLATZ
#print axioms CollatzDevelopedEquivalence.BAD_BASIN_ZERO_AND_HARMONIC_POSITIVITY_IFF_COLLATZ

#check CollatzDevelopedEquivalence.SIX_STEP_FRONTIER_MAZUR_CLOSURE
#print axioms CollatzDevelopedEquivalence.SIX_STEP_FRONTIER_MAZUR_CLOSURE

#check CollatzDevelopedEquivalence.MAZUR_IMPLIES_FRONTIER_IFF_COLLATZ
#print axioms CollatzDevelopedEquivalence.MAZUR_IMPLIES_FRONTIER_IFF_COLLATZ

#check CollatzDevelopedEquivalence.MAZUR_IMPLIES_HARD_FRONTIER_IFF_COLLATZ
#print axioms CollatzDevelopedEquivalence.MAZUR_IMPLIES_HARD_FRONTIER_IFF_COLLATZ

#check CollatzDevelopedEquivalence.MAZUR_IMPLIES_BAD_BASIN_ZERO_IFF_COLLATZ
#print axioms CollatzDevelopedEquivalence.MAZUR_IMPLIES_BAD_BASIN_ZERO_IFF_COLLATZ

#check CollatzDevelopedEquivalence.MAZUR_IMPLIES_FRONTIER_IFF_BAD_BASIN_ZERO
#print axioms CollatzDevelopedEquivalence.MAZUR_IMPLIES_FRONTIER_IFF_BAD_BASIN_ZERO

#check CollatzDevelopedEquivalence.MAZUR_IMPLIES_NOT_COLLATZ_IFF_EVENTUAL_POSITIVE_LAYER_FLOOR
#print axioms CollatzDevelopedEquivalence.MAZUR_IMPLIES_NOT_COLLATZ_IFF_EVENTUAL_POSITIVE_LAYER_FLOOR

#check CollatzDevelopedEquivalence.COLLATZ_IMPLIES_LAYER_MAX_ZERO
#print axioms CollatzDevelopedEquivalence.COLLATZ_IMPLIES_LAYER_MAX_ZERO

#check CollatzDevelopedEquivalence.LAYER_MAX_ZERO_IMPLIES_FRONTIER
#print axioms CollatzDevelopedEquivalence.LAYER_MAX_ZERO_IMPLIES_FRONTIER

#check CollatzDevelopedEquivalence.MAZUR_IMPLIES_LAYER_MAX_ZERO_IFF_COLLATZ
#print axioms CollatzDevelopedEquivalence.MAZUR_IMPLIES_LAYER_MAX_ZERO_IFF_COLLATZ

#check CollatzDevelopedLiterature.FRONTIER_A_IFF_COLLATZ
#print axioms CollatzDevelopedLiterature.FRONTIER_A_IFF_COLLATZ

#check CollatzDevelopedLiterature.HARD_FRONTIER_IFF_COLLATZ
#print axioms CollatzDevelopedLiterature.HARD_FRONTIER_IFF_COLLATZ

#check CollatzDevelopedLiterature.FRONTIER_A_IMPLIES_COLLATZ
#print axioms CollatzDevelopedLiterature.FRONTIER_A_IMPLIES_COLLATZ

#check CollatzEquivalence.FRONTIER_A_IFF_COLLATZ_USING_MAZUR
#print axioms CollatzEquivalence.FRONTIER_A_IFF_COLLATZ_USING_MAZUR
