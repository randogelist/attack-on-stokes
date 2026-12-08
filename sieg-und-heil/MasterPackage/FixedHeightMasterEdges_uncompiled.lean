import MasterPackage.FixedHeightPoissonEdges_uncompiled
import MasterPackage.IndependentNormalizedMasterClosure_uncompiled
import MasterPackage.IndependentDenseChartEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.FixedHeightMasterEdges

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open MomentBKQRRib GPTraceMomentRib
open IndependentNormalizedMasterClosure
open IndependentGlobalZeroDefectEdges IndependentDenseOnePointEdges
open IndependentDenseChartEdges
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffineSingularSeriesConvergenceV34 NativeCayleyMinimalAX
open FixedHeightPoissonEdges

/-!
SOURCE ONLY — UNCOMPILED.
Use the concurrent enumeration-free zero-line carrier and four-sector
packing. Construct the logistic atomic transform on those exact packed
coordinates. A single fixed-height sequence of imaginary samples is
equivalent to the repaired AHVR master. The prior rational-squash
Herglotz formulation is equivalent by the shared packed convergence
criterion, not by equality of the two analytic functions.

No zero enumeration, assumed characterwise sharp endpoint, external
Herglotz interpolation, boundary provider, or variable sampling height
is a premise. The approximate one-point task presentation remains.
The dense-chart variant constructs that presentation from its explicit
local operator-bound and coverage hypotheses. All source dependencies,
including the V34 arithmetic providers, require their own checks.
-/

def fixedMasterProbe (M : HausdorffMomentData) (r m : ℕ) : ℝ :=
  fixedProbe (AtomicHerglotzEncoding.encodedMass (packedMoment M r)) m

def fixedMasterTarget (M : HausdorffMomentData) (m : ℕ) : ℝ :=
  fixedProbe (AtomicHerglotzEncoding.encodedMass (packedTarget M)) m

def FixedHeightMasterRoot (M : HausdorffMomentData) : Prop :=
  ∀ m : ℕ, Tendsto (fun r => fixedMasterProbe M r m) atTop
    (𝓝 (fixedMasterTarget M m))

theorem PACKED_CONVERGENCE_IFF_FIXED_HEIGHT (M : HausdorffMomentData) :
    PackedConvergence M ↔ FixedHeightMasterRoot M :=
  REAL_COORDINATES_IFF_FIXED_PROBES (packedMoment M) (packedTarget M)

theorem FOUR_GP_IFF_FIXED_HEIGHT (M : HausdorffMomentData) :
    FourSectorGP M ↔ FixedHeightMasterRoot M :=
  (FOUR_GP_IFF_PACKED_CONVERGENCE M).trans
    (PACKED_CONVERGENCE_IFF_FIXED_HEIGHT M)

theorem SINGLE_INTERIOR_HERGLOTZ_IFF_FIXED_HEIGHT (M : HausdorffMomentData) :
    SingleInteriorHerglotzRoot M ↔ FixedHeightMasterRoot M :=
  (PACKED_CONVERGENCE_IFF_SINGLE_HERGLOTZ M).symm.trans
    (PACKED_CONVERGENCE_IFF_FIXED_HEIGHT M)

theorem MASTER_AHVR_IFF_FIXED_HEIGHT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (hs : AffineSingularSeriesSector)
    (strip : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      FixedHeightMasterRoot (globalRepairedTower U AX P) :=
  (MASTER_AHVR_IFF_FOUR_GP U AX P hs strip).trans
    (FOUR_GP_IFF_FIXED_HEIGHT _)

theorem NATIVE_CAYLEY_MASTER_IFF_FIXED_HEIGHT
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      FixedHeightMasterRoot
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) :=
  MASTER_AHVR_IFF_FIXED_HEIGHT U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
    NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE

theorem NATIVE_CAYLEY_FIXED_HEIGHT_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (h : FixedHeightMasterRoot
      (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) ∧
      CHALLENGERS U :=
  NATIVE_CAYLEY_SINGLE_HERGLOTZ_MASTER_AND_CHALLENGERS U P
    ((SINGLE_INTERIOR_HERGLOTZ_IFF_FIXED_HEIGHT _).mpr h)

/-- A second entry uses the explicit dense-chart approximation mechanism. -/
theorem DENSE_CHART_FIXED_HEIGHT_MASTER_IFF
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : UniversalCompletedLFamily) (D : SharpDenseChartSystem E) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      FixedHeightMasterRoot
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS D.toApproximate) :=
  NATIVE_CAYLEY_MASTER_IFF_FIXED_HEIGHT U D.toApproximate

theorem DENSE_CHART_FIXED_HEIGHT_TO_CHALLENGERS
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : UniversalCompletedLFamily) (D : SharpDenseChartSystem E)
    (h : FixedHeightMasterRoot
      (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS D.toApproximate)) :
    CHALLENGERS U :=
  (NATIVE_CAYLEY_FIXED_HEIGHT_MASTER_AND_CHALLENGERS U D.toApproximate h).2

end MasterPackage.FixedHeightMasterEdges
