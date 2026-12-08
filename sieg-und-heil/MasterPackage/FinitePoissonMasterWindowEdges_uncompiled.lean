import MasterPackage.FinitePoissonResidualEdges_uncompiled
import MasterPackage.FixedHeightMasterEdges_uncompiled
import MasterPackage.AffineFiniteWindowError_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.FinitePoissonMasterWindowEdges

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open MomentBKQRRib
open IndependentNormalizedMasterClosure
open IndependentGlobalZeroDefectEdges IndependentDenseOnePointEdges
open AtomicHerglotzEncoding FinitePoissonResidualEdges
open AffineCorrelationSectorGPRib ChallengerDefinitions
open AffinePrimePowerStrippingV31 AffineFiniteWindowError_uncompiled
open NativeCayleyMinimalAX

/-!
SOURCE ONLY — UNCOMPILED.

The finite Poisson residual is one scalar built from a finite square
matrix, not a prefix of an infinite transform. Its entries use the
literal packed master coordinates, which may themselves be classical
or noncomputable. This is a finite-dimensional reduction, not a claim
of executable evaluation of the global Cayley supremum or singular series.

The second edge decodes a certified error at an actual affine task into
two literal Mangoldt prefix errors, and feeds the existing prime-window
margin theorem. A positive signed margin is still required; none is
asserted for an untested window.
-/

def packedMass (M : HausdorffMomentData) (r : ℕ) : ℕ → ℝ :=
  encodedMass (packedMoment M r)

def packedTargetMass (M : HausdorffMomentData) : ℕ → ℝ :=
  encodedMass (packedTarget M)

def finiteMasterResidual (M : HausdorffMomentData) (r K : ℕ) : ℝ :=
  finiteResidual (packedMass M r) (packedTargetMass M) K

def finiteMasterBudget (M : HausdorffMomentData) (r K : ℕ) : ℝ :=
  finiteErrorBudget (packedMass M r) (packedTargetMass M) K

def FiniteDiagonalMasterRoot (M : HausdorffMomentData) (K : ℕ → ℕ) : Prop :=
  Tendsto (fun r => finiteMasterResidual M r (K r)) atTop (𝓝 0)

theorem PACKED_CONVERGENCE_IFF_FINITE_DIAGONAL
    (M : HausdorffMomentData) (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    PackedConvergence M ↔ FiniteDiagonalMasterRoot M K :=
  REAL_COORDINATES_IFF_FINITE_DIAGONAL_RESIDUAL
    (packedMoment M) (packedTarget M) K hK

theorem NATIVE_CAYLEY_MASTER_IFF_FINITE_DIAGONAL
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      FiniteDiagonalMasterRoot
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) K :=
  (NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ U P).trans
    ((PACKED_CONVERGENCE_IFF_SINGLE_HERGLOTZ _).symm.trans
      (PACKED_CONVERGENCE_IFF_FINITE_DIAGONAL _ K hK))

theorem NATIVE_CAYLEY_MASTER_IFF_SQUARE_RESIDUAL
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      FiniteDiagonalMasterRoot
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) id :=
  NATIVE_CAYLEY_MASTER_IFF_FINITE_DIAGONAL U P id tendsto_id

theorem FINITE_DIAGONAL_MASTER_TO_SIX_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop)
    (h : FiniteDiagonalMasterRoot
      (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) K) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS
    U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    ((NATIVE_CAYLEY_MASTER_IFF_FINITE_DIAGONAL U P K hK).mpr h)

/-- The literal affine task's slot in the packed four-sector sequence. -/
def packedAffineIndex (S : FiniteAffineSystem) : ℕ :=
  4 * affineCorrelationTaskCode S + 2

theorem packedAffineIndex_sector (S : FiniteAffineSystem) :
    rootSector (packedAffineIndex S) = .affineCorrelation := by
  have hm : packedAffineIndex S % 4 = 2 := by
    unfold packedAffineIndex
    omega
  simp [rootSector, hm]

theorem packedAffineIndex_coordinate (S : FiniteAffineSystem) :
    packedAffineIndex S / 4 = affineCorrelationTaskCode S := by
  unfold packedAffineIndex
  omega

theorem packedAffineValue
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (S : FiniteAffineSystem)
    (hS : S.Eligible) (X : ℕ) :
    packedMoment (globalRepairedTower U AX P) X (packedAffineIndex S) =
      S.weightedCorrelation X / (X : ℝ) := by
  classical
  unfold packedMoment
  rw [packedAffineIndex_sector, packedAffineIndex_coordinate]
  change affineCorrelationTraceValue (affineCorrelationTaskCode S) X = _
  simp [affineCorrelationTraceValue, hS]

theorem packedAffineTarget
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (S : FiniteAffineSystem)
    (hS : S.Eligible) :
    packedTarget (globalRepairedTower U AX P) (packedAffineIndex S) =
      S.singularSeries := by
  classical
  unfold packedTarget
  rw [packedAffineIndex_sector, packedAffineIndex_coordinate]
  change affineCorrelationTraceTarget (affineCorrelationTaskCode S) = _
  simp [affineCorrelationTraceTarget, hS]

/-- From a finite matrix residual and the explicit local logistic gap,
recover the normalized error of one actual affine prime-pattern task. -/
theorem FINITE_MASTER_BUDGET_TO_AFFINE_NORMALIZED_ERROR
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (S : FiniteAffineSystem)
    (hS : S.Eligible) (X K : ℕ) (δ : ℝ)
    (h : finiteMasterBudget (globalRepairedTower U AX P) X K <
      decodingGap (packedAffineIndex S) S.singularSeries δ) :
    |S.weightedCorrelation X / (X : ℝ) - S.singularSeries| < δ := by
  let M := globalRepairedTower U AX P
  have ht := FINITE_RESIDUAL_TO_RAW_ERROR
    (packedMoment M X) (packedTarget M) K (packedAffineIndex S) δ (by
      change finiteMasterBudget M X K <
        decodingGap (packedAffineIndex S) (packedTarget M (packedAffineIndex S)) δ
      rw [packedAffineTarget U AX P S hS]
      exact h)
  rw [packedAffineValue U AX P S hS X, packedAffineTarget U AX P S hS] at ht
  exact ht

theorem affinePrefixError_le_of_normalized_error
    (S : FiniteAffineSystem) (X : ℕ) (hX : 0 < X) (δ : ℝ)
    (h : |S.weightedCorrelation X / (X : ℝ) - S.singularSeries| ≤ δ) :
    affinePrefixError S S.singularSeries X ≤ δ * (X : ℝ) := by
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have heq : S.weightedCorrelation X - S.singularSeries * (X : ℝ) =
      (S.weightedCorrelation X / (X : ℝ) - S.singularSeries) * (X : ℝ) := by
    field_simp [hXR.ne'] <;> ring
  rw [affinePrefixError, heq, abs_mul, abs_of_nonneg hXR.le]
  exact mul_le_mul_of_nonneg_right h hXR.le

/-- Two finite matrix residual certificates imply an ACTUAL prime
pattern in (X,Y], provided the literal contamination budget leaves
a positive window margin. This is a finite theorem, not an asymptotic
existence claim or an assertion that the hypotheses hold for a given X. -/
theorem TWO_FINITE_MASTER_BUDGETS_TO_AFFINE_WINDOW_HIT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (S : FiniteAffineSystem)
    (hS : S.Eligible) (X Y KX KY : ℕ) (hX : 0 < X) (hXY : X ≤ Y)
    (δX δY C : ℝ)
    (hLeft : finiteMasterBudget (globalRepairedTower U AX P) X KX <
      decodingGap (packedAffineIndex S) S.singularSeries δX)
    (hRight : finiteMasterBudget (globalRepairedTower U AX P) Y KY <
      decodingGap (packedAffineIndex S) S.singularSeries δY)
    (hCont : affinePrimePowerContamination S 1 Y ≤ C)
    (hMargin : δX * (X : ℝ) + δY * (Y : ℝ) + C <
      S.singularSeries * ((Y : ℝ) - (X : ℝ))) :
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  have hY : 0 < Y := lt_of_lt_of_le hX hXY
  have hx := affinePrefixError_le_of_normalized_error S X hX δX
    (FINITE_MASTER_BUDGET_TO_AFFINE_NORMALIZED_ERROR
      U AX P S hS X KX δX hLeft).le
  have hy := affinePrefixError_le_of_normalized_error S Y hY δY
    (FINITE_MASTER_BUDGET_TO_AFFINE_NORMALIZED_ERROR
      U AX P S hS Y KY δY hRight).le
  apply FINITE_WINDOW_HIT_OF_ERROR_BUDGET S S.singularSeries X Y hXY
  linarith

/-- The explicit V32 contamination envelope may replace a directly
computed contamination bound. Its constant and validity remain explicit. -/
theorem TWO_FINITE_MASTER_BUDGETS_TO_WINDOW_OF_ENVELOPE
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (S : FiniteAffineSystem)
    (hS : S.Eligible) (X Y KX KY : ℕ) (hX : 0 < X) (hXY : X ≤ Y)
    (δX δY C : ℝ)
    (hLeft : finiteMasterBudget (globalRepairedTower U AX P) X KX <
      decodingGap (packedAffineIndex S) S.singularSeries δX)
    (hRight : finiteMasterBudget (globalRepairedTower U AX P) Y KY <
      decodingGap (packedAffineIndex S) S.singularSeries δY)
    (hCont : affinePrimePowerContamination S 1 Y ≤ contaminationEnvelope S C Y)
    (hMargin : δX * (X : ℝ) + δY * (Y : ℝ) + contaminationEnvelope S C Y <
      S.singularSeries * ((Y : ℝ) - (X : ℝ))) :
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n :=
  TWO_FINITE_MASTER_BUDGETS_TO_AFFINE_WINDOW_HIT U AX P S hS
    X Y KX KY hX hXY δX δY (contaminationEnvelope S C Y)
    hLeft hRight hCont hMargin

end MasterPackage.FinitePoissonMasterWindowEdges
