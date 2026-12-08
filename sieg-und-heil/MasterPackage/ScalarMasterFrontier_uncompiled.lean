import MasterPackage.ScalarGPDefect_uncompiled
import MasterPackage.RepairedFourSectorMaster_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.ScalarMasterFrontier_uncompiled

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open MomentBKQRRib
open FiveFormulations
open IndependentDenseOnePointEdges
open ZeroLineSectorGPRib
open RepairedFourSectorMaster_uncompiled
open NativeCayleyMinimalAX
open AffineSingularSeriesConvergenceV34
open ScalarGPDefect_uncompiled

/-! UNCOMPILED. One bounded nonnegative scalar limit reconstructs the
four independent GP coordinates, using the genuine V34 arithmetic
candidate rather than assuming a singular-series convergence provider.
The zero and approximate one-point presentations remain explicit. -/

def retainedSectors : Finset MasterSector :=
  {.zeroLine, .onePoint, .affineCorrelation, .goldbachReflection}

def masterDefect (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (r : ℕ) : ℝ :=
  jointDefect (gpTraceDataOfHausdorff
    (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P))
    retainedSectors r

theorem masterDefect_nonneg (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (r : ℕ) : 0 ≤ masterDefect U P0 P r :=
  jointDefect_nonneg _ _ r

theorem SCALAR_MASTER_IFF_FOUR_GP
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation) :
    Tendsto (masterDefect U P0 P) atTop (𝓝 0) ↔
      REPAIRED_GP_FOUR U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P := by
  let G := gpTraceDataOfHausdorff
    (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P)
  change Tendsto (jointDefect G retainedSectors) atTop (𝓝 0) ↔
    GPTraceMomentAt G .zeroLine ∧ GPTraceMomentAt G .onePoint ∧
      GPTraceMomentAt G .affineCorrelation ∧ GPTraceMomentAt G .goldbachReflection
  rw [JOINT_SCALAR_ZERO_IFF_GP]
  constructor
  · intro h
    exact ⟨h .zeroLine (by simp [retainedSectors]),
      h .onePoint (by simp [retainedSectors]),
      h .affineCorrelation (by simp [retainedSectors]),
      h .goldbachReflection (by simp [retainedSectors])⟩
  · rintro ⟨hZ, hOne, hA, hG⟩ s hs
    cases s <;> simp [retainedSectors] at hs
    · exact hZ
    · exact hOne
    · exact hA
    · exact hG

theorem SCALAR_MASTER_IFF_AHVR
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation) :
    Tendsto (masterDefect U P0 P) atTop (𝓝 0) ↔
      MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS :=
  (SCALAR_MASTER_IFF_FOUR_GP U P0 P).trans
    (REPAIRED_MASTER_IFF_FOUR_GP U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      P0 P NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
      NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE).symm

theorem SCALAR_MASTER_ZERO_TO_ALL_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (h : Tendsto (masterDefect U P0 P) atTop (𝓝 0)) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U
    NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    ((SCALAR_MASTER_IFF_AHVR U P0 P).mp h)

theorem SCALAR_MASTER_ZERO_TO_FOUR_FORMULATIONS_AND_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (h : Tendsto (masterDefect U P0 P) atTop (𝓝 0)) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ∧
      GPTraceMomentFormulation (gpTraceDataOfHausdorff
        (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P)) ∧
      HVRMomentFormulation (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P) ∧
      BKQRFormulation (derivedBKQRData
        (repairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P0 P)) ∧
      CHALLENGERS U := by
  let AX := NATIVE_CAYLEY_MINIMAL_AX_INPUTS
  let M := repairedTower U AX P0 P
  have hM := (SCALAR_MASTER_IFF_AHVR U P0 P).mp h
  have hGP : GPTraceMomentFormulation (gpTraceDataOfHausdorff M) := by
    intro s
    exact (REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P0 P
      NATIVE_AFFINE_SINGULAR_SERIES_SECTOR s).mp (hM s)
  have hHVR := (CANONICAL_GP_TRACE_MOMENT_IFF_HVR_MOMENT M).mp hGP
  have hBKQR := (HVR_MOMENT_IFF_DERIVED_BKQR M).mp hHVR
  exact ⟨hM, hGP, hHVR, hBKQR, SCALAR_MASTER_ZERO_TO_ALL_CHALLENGERS U P0 P h⟩

end MasterPackage.ScalarMasterFrontier_uncompiled
