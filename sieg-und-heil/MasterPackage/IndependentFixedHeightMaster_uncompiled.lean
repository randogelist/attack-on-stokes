import MasterPackage.IndependentFixedHeightInverse_uncompiled
import MasterPackage.IndependentNormalizedMasterClosure_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.IndependentFixedHeightMaster

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal
open MomentBKQRRib GPTraceMomentRib GenuineHerglotz
open IndependentNormalizedHerglotzEdges IndependentFixedHeightKernel
open IndependentFixedHeightInverse IndependentNormalizedMasterClosure
open IndependentGlobalZeroDefectEdges IndependentDenseOnePointEdges
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffineSingularSeriesConvergenceV34 NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
One fixed horizontal line replaces the full upper-half-plane quantifier in
the normalized master front door. Only the imaginary parts at integer
real coordinates are sampled. The analytic function is the constructed
positive atomic encoding, not an actual L-function logarithmic derivative.
The retained conjectural arithmetic coordinates are not proved here.
-/

def FixedHeightMasterRoot (M : HausdorffMomentData) : Prop :=
  ∀ m : ℕ, Tendsto
    (fun r => (packedHerglotzProfile M r (Complex.mk (m : ℝ) fixedHeight)).im)
    atTop
    (𝓝 ((packedHerglotzTarget M (Complex.mk (m : ℝ) fixedHeight)).im))

theorem PACKED_CONVERGENCE_IFF_FIXED_HEIGHT (M : HausdorffMomentData) :
    PackedConvergence M ↔ FixedHeightMasterRoot M :=
  RAW_COORDINATES_IFF_FIXED_IMAG_SAMPLES (packedMoment M) (packedTarget M)

theorem FOUR_GP_IFF_FIXED_HEIGHT (M : HausdorffMomentData) :
    FourSectorGP M ↔ FixedHeightMasterRoot M :=
  (FOUR_GP_IFF_PACKED_CONVERGENCE M).trans
    (PACKED_CONVERGENCE_IFF_FIXED_HEIGHT M)

theorem SINGLE_INTERIOR_HERGLOTZ_IFF_FIXED_HEIGHT (M : HausdorffMomentData) :
    SingleInteriorHerglotzRoot M ↔ FixedHeightMasterRoot M :=
  (PACKED_CONVERGENCE_IFF_SINGLE_HERGLOTZ M).symm.trans
    (PACKED_CONVERGENCE_IFF_FIXED_HEIGHT M)

/-- Generic root equivalence, keeping the arithmetic providers visible. -/
theorem MASTER_AHVR_IFF_FIXED_HEIGHT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (hs : AffineSingularSeriesSector)
    (strip : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      FixedHeightMasterRoot (globalRepairedTower U AX P) :=
  (MASTER_AHVR_IFF_FOUR_GP U AX P hs strip).trans
    (FOUR_GP_IFF_FIXED_HEIGHT _)

/-- The V34 arithmetic sources remove separate stripping and positivity fields. -/
theorem NATIVE_CAYLEY_MASTER_IFF_FIXED_HEIGHT
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      FixedHeightMasterRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) :=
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

/-- Quantitative finite probe receiving statement for the packed mass vector.
A finite prefix guarantees a uniform error bound on encoded masses, not on
the unbounded raw coordinates. In particular it is not a finite certificate
of a conjectural limiting statement. -/
theorem PACKED_FIXED_HEIGHT_FINITE_PREFIX_CONTROL
    (M : HausdorffMomentData) (r N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hTail : ∀ n : ℕ, N ≤ n → 2 * dyadicWeight n ≤ ε/2)
    (hHead : ∀ n : ℕ, n < N →
      fixedHeight *
        |(packedHerglotzProfile M r (Complex.mk (n : ℝ) fixedHeight)).im -
          (packedHerglotzTarget M (Complex.mk (n : ℝ) fixedHeight)).im| ≤ ε/4) :
    ∀ m : ℕ,
      |encodedMass m (packedMoment M r m) -
        encodedMass m (packedTarget M m)| ≤ ε/2 := by
  intro m
  have hp : ∀ n : ℕ, n < N →
      |fixedProbeDifference (packedMoment M r) (packedTarget M) n| ≤ ε/4 := by
    intro n hn
    have hh := hHead n hn
    unfold fixedProbeDifference
    rw [← ENCODED_POISSON_INTERIOR_READOUT _ n fixedHeight_pos,
      ← ENCODED_POISSON_INTERIOR_READOUT _ n fixedHeight_pos,
      ← mul_sub, abs_mul, abs_of_pos fixedHeight_pos]
    exact hh
  exact (abs_massDifference_le_sup (packedMoment M r) (packedTarget M) m).trans
    (FIXED_PROBE_FINITE_PREFIX_CONTROL (packedMoment M r) (packedTarget M) N hε hTail hp)

#print axioms PACKED_CONVERGENCE_IFF_FIXED_HEIGHT
#print axioms SINGLE_INTERIOR_HERGLOTZ_IFF_FIXED_HEIGHT
#print axioms NATIVE_CAYLEY_MASTER_IFF_FIXED_HEIGHT
#print axioms NATIVE_CAYLEY_FIXED_HEIGHT_MASTER_AND_CHALLENGERS
#print axioms PACKED_FIXED_HEIGHT_FINITE_PREFIX_CONTROL

end MasterPackage.IndependentFixedHeightMaster
