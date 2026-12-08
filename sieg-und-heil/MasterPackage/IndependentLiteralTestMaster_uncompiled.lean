import MasterPackage.IndependentCountableSharpTests_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace MasterPackage.IndependentLiteralTestMaster

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open AffineCorrelationSectorGPRib
open IndependentDenseOnePointEdges IndependentGlobalZeroDefectEdges
open IndependentNormalizedMasterClosure IndependentGramMasterObstructions
open IndependentMovingGramRoot IndependentSubsqrtGramDensity
open IndependentDensityOneDiagonal IndependentDensityOneSharpL1
open IndependentGoodCutoffAbel IndependentSubsqrtSharpFrontdoor
open IndependentSubsqrtFullMaster IndependentCountableSharpTests
open OnePointSectorGPRib NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Define the Gram tower BEFORE receiving any reconstruction or density
hypothesis. The one-point coordinates are fixed literal compact tests:
graph-dense tests and Banach-Steinhaus boundedness witnesses. The former
ApproximateSharpPresentation is built only AFTER these selected
coordinates converge. The enumeration is classical, not computational.
-/

def literalTestBackground
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs) :
    HausdorffMomentData where
  moment := fun s X m =>
    match s with
    | .zeroLine => globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U
    | _ => match s with
      | .onePoint => (literalTestAt m).primeStatistic X
      | _ => 0
  targetMoment := fun s m =>
    match s with
    | .zeroLine => 0
    | _ => match s with
      | .onePoint => (literalTestAt m).zeroStatistic
      | _ => 0

def literalTestTower
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs) :
    HausdorffMomentData :=
  hausdorffWithAllArithmeticTraces (literalTestBackground U AX)

theorem literalTestTower_eq_repaired
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (h : LiteralTestConvergence) :
    literalTestTower U AX =
      globalRepairedTower U AX (presentationOfLiteralTestConvergence h) := by
  rfl

theorem packed_literal_test_value
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs) (r m : ℕ) :
    packedMoment (literalTestTower U AX) r (4*m+1) =
      (literalTestAt m).primeStatistic r := by
  have hm : (4*m+1)%4=1 := by omega
  have hd : (4*m+1)/4=m := by omega
  unfold packedMoment
  simp only [rootSector,hm,hd,Nat.one_ne_zero,if_false,if_true] <;> rfl

theorem packed_literal_test_target
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs) (m : ℕ) :
    packedTarget (literalTestTower U AX) (4*m+1) =
      (literalTestAt m).zeroStatistic := by
  have hm : (4*m+1)%4=1 := by omega
  have hd : (4*m+1)/4=m := by omega
  unfold packedTarget
  simp only [rootSector,hm,hd,Nat.one_ne_zero,if_false,if_true] <;> rfl

theorem FULL_GRAM_ZERO_TO_SELECTED_TESTS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : GramMasterRoot (literalTestTower U AX) cut) :
    LiteralTestConvergence := by
  have hp := (PACKED_CONVERGENCE_IFF_GRAM_ZERO _ cut hc).mpr h
  intro m
  have hh := hp (4*m+1)
  simpa only [packed_literal_test_value U AX,packed_literal_test_target U AX] using hh

theorem SELECTED_TEST_SHORT_GAP_SMALL (m : ℕ) (K ε : ℝ)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ A X : ℕ, R ≤ A → A ≤ X →
      (X : ℝ)-(A : ℝ) ≤ K*Real.sqrt (A : ℝ) →
      dist ((literalTestAt m).primeStatistic X)
        ((literalTestAt m).primeStatistic A) < ε := by
  let T := literalTestAt m
  letI : NeZero T.modulus := ⟨T.modulus_ne_zero⟩
  have h := SHARP_STATISTIC_SQRT_GAP_SMALL T.character T.test K ε hK hε
  simpa only [T,PrimitiveSharpTask.primeStatistic,sharpPrimeStatistic] using h

/-- The good-cutoff argument uses only selected tests, not the
unconstructed all-test approximation provider. -/
theorem SUBSQRT_GRAM_TO_SELECTED_TESTS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (literalTestTower U AX) cut) :
    LiteralTestConvergence := by
  let M := literalTestTower U AX
  obtain ⟨G,_,hcover,hv⟩ := SUBSQRT_ZERO_TO_DENSE_GOOD_COVER
    (packedGramEnergy M cut)
    (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
  have hp := COORDINATE_LIMIT_ON_OF_GRAM_VANISHES_ON M cut hc G hv
  obtain ⟨K,hK,hcover⟩ := hcover
  intro m
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A0,hA0⟩ := SELECTED_TEST_SHORT_GAP_SMALL m K (ε/2) hK (by linarith)
  obtain ⟨A1,hA1⟩ := hp (4*m+1) (ε/2) (by linarith)
  obtain ⟨R,hR⟩ := hcover (max A0 A1)
  refine ⟨R,?_⟩
  intro X hX
  obtain ⟨A,hAg,hA,hAX,hgap⟩ := hR X hX
  have h0 := hA0 A X ((le_max_left _ _).trans hA) hAX hgap
  have h1 := hA1 A ((le_max_right _ _).trans hA) hAg
  change dist (packedMoment (literalTestTower U AX) A (4*m+1))
    (packedTarget (literalTestTower U AX) (4*m+1)) < ε/2 at h1
  rw [packed_literal_test_value,packed_literal_test_target] at h1
  exact (dist_triangle ((literalTestAt m).primeStatistic X)
    ((literalTestAt m).primeStatistic A) (literalTestAt m).zeroStatistic).trans_lt
      (by linarith only [h0,h1])

theorem LITERAL_TOWER_SUBSQRT_TO_SHARP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (literalTestTower U AX) cut) :
    AHVRPNT_UNCONDITIONAL :=
  LITERAL_TEST_CONVERGENCE_IFF_SHARP.mp
    (SUBSQRT_GRAM_TO_SELECTED_TESTS U AX cut hc h)

theorem NATIVE_LITERAL_TOWER_GRAM_ZERO_IFF_MASTER
    (U : UniversalCompletedLFamily)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) :
    GramMasterRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut ↔
      MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  constructor
  · intro h
    have ht := FULL_GRAM_ZERO_TO_SELECTED_TESTS U AX cut hc h
    let P := presentationOfLiteralTestConvergence ht
    have he : literalTestTower U AX = globalRepairedTower U AX P :=
      literalTestTower_eq_repaired U AX ht
    rw [he] at h
    exact (NATIVE_CAYLEY_MASTER_IFF_GRAM_ZERO U P cut hc).mpr h
  · intro h
    have hs : AHVRPNT_UNCONDITIONAL :=
      SHARP_LIFT_IFF_LITERAL_AHVRPNT.mp (h .onePoint)
    have ht := LITERAL_TEST_CONVERGENCE_IFF_SHARP.mpr hs
    let P := presentationOfLiteralTestConvergence ht
    have he : literalTestTower U AX = globalRepairedTower U AX P :=
      literalTestTower_eq_repaired U AX ht
    rw [he]
    exact (NATIVE_CAYLEY_MASTER_IFF_GRAM_ZERO U P cut hc).mp h

/-- No ApproximateSharpPresentation or separate harmonic / oscillation
provider occurs in the receiving signature. This is a new conditional
root, not an inhabitant of the root or a finite numerical criterion. -/
theorem NATIVE_LITERAL_TOWER_SUBSQRT_TO_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS)) ∧
      CHALLENGERS U := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  have ht := SUBSQRT_GRAM_TO_SELECTED_TESTS U AX cut hc h
  let P := presentationOfLiteralTestConvergence ht
  have he : literalTestTower U AX = globalRepairedTower U AX P :=
    literalTestTower_eq_repaired U AX ht
  rw [he] at h ⊢
  exact NATIVE_CAYLEY_SUBSQRT_GRAM_TO_MASTER_AND_CHALLENGERS U P cut hc h

theorem NATIVE_LITERAL_TOWER_SUBSQRT_TO_FULL_GRAM_ZERO
    (U : UniversalCompletedLFamily)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut) :
    GramMasterRoot (literalTestTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS) cut :=
  (NATIVE_LITERAL_TOWER_GRAM_ZERO_IFF_MASTER U cut hc).mpr
    (NATIVE_LITERAL_TOWER_SUBSQRT_TO_MASTER_AND_CHALLENGERS U cut hc h).1.1

#print axioms literalTestTower_eq_repaired
#print axioms SUBSQRT_GRAM_TO_SELECTED_TESTS
#print axioms NATIVE_LITERAL_TOWER_GRAM_ZERO_IFF_MASTER
#print axioms NATIVE_LITERAL_TOWER_SUBSQRT_TO_MASTER_AND_CHALLENGERS

end MasterPackage.IndependentLiteralTestMaster
