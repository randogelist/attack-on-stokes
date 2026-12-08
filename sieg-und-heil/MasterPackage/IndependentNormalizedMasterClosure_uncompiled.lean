import MasterPackage.IndependentNormalizedHerglotzEdges_uncompiled
import MasterPackage.IndependentGlobalZeroDefectEdges_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled
import MasterPackage.NativeCayleyMinimalAX

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.IndependentNormalizedMasterClosure

open LanglandsAssembly
open SectorIdentity SectorIdentityMinimal
open MomentBKQRRib GPTraceMomentRib CanonicalGPHVRRib
open FiveFormulations FiveFormulationsV2 GenuineHerglotz
open IndependentNormalizedHerglotzEdges
open IndependentDenseOnePointEdges IndependentGlobalZeroDefectEdges
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffineTailTwinReductionV30 ArithmeticSpecialisations
open AffineSingularSeriesConvergenceV34 NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
This alternative front door replaces both unrealizable historical
presentation/interpolation requirements. It uses a literal four-sector root,
a countable approximate one-point presentation, and a constructed genuine
Herglotz profile. The global Cayley supremum is not a finite certificate.
V34 supplies genuine singular convergence and stripping at source level;
the generic theorems below retain those inputs for modular testing.
-/

def normalizedRepresentations (M : HausdorffMomentData) : RepresentationFamilies where
  gp := GPTraceMomentAt (gpTraceDataOfHausdorff M)
  hvr := HVRMomentAt M
  bkqr := BKQRAt (derivedBKQRData M)
  herglotz := GenuineHerglotzAt (normalizedHerglotzData M)

def normalizedMasterAtlas
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (hs : AffineSingularSeriesSector) :
    MasterEquivalenceAtlasMinimal U AX
      (normalizedRepresentations (globalRepairedTower U AX P)) where
  ahvr_iff_gp := GLOBAL_REPAIRED_ALL_SECTOR_AHVR_IFF_GP U AX P hs
  gp_iff_hvr := CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
    (globalRepairedTower U AX P)
  hvr_iff_bkqr := HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT
    (globalRepairedTower U AX P)
  bkqr_iff_herglotz := DERIVED_BKQR_IFF_NORMALIZED_HERGLOTZ
    (globalRepairedTower U AX P)

def FourSectorGP (M : HausdorffMomentData) : Prop :=
  GPTraceMomentAt (gpTraceDataOfHausdorff M) .zeroLine ∧
  GPTraceMomentAt (gpTraceDataOfHausdorff M) .onePoint ∧
  GPTraceMomentAt (gpTraceDataOfHausdorff M) .affineCorrelation ∧
  GPTraceMomentAt (gpTraceDataOfHausdorff M) .goldbachReflection

theorem MASTER_AHVR_IFF_FOUR_GP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (hs : AffineSingularSeriesSector)
    (strip : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      FourSectorGP (globalRepairedTower U AX P) := by
  let A := normalizedMasterAtlas U AX P hs
  constructor
  · intro h
    exact ⟨(A.ahvr_iff_gp .zeroLine).mp (h .zeroLine),
      (A.ahvr_iff_gp .onePoint).mp (h .onePoint),
      (A.ahvr_iff_gp .affineCorrelation).mp (h .affineCorrelation),
      (A.ahvr_iff_gp .goldbachReflection).mp (h .goldbachReflection)⟩
  · rintro ⟨hz, ho, ha, hg⟩
    have hAff : AffineSector := (A.ahvr_iff_gp .affineCorrelation).mpr ha
    have hTail := AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
      (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp hAff).2 strip
    have hTwin : TwinGPTailSector := AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mp
      (AFFINE_TAIL_TO_TWIN_PRIME hTail)
    intro s
    cases s with
    | zeroLine => exact (A.ahvr_iff_gp .zeroLine).mpr hz
    | onePoint => exact (A.ahvr_iff_gp .onePoint).mpr ho
    | affineCorrelation => exact hAff
    | affineTail => exact hTail
    | twinPair => exact hTwin
    | goldbachReflection => exact (A.ahvr_iff_gp .goldbachReflection).mpr hg

/-- Interleave the four literal retained coordinates in one countable tower. -/
def rootSector (n : ℕ) : MasterSector :=
  if n % 4 = 0 then .zeroLine
  else if n % 4 = 1 then .onePoint
  else if n % 4 = 2 then .affineCorrelation
  else .goldbachReflection

def packedMoment (M : HausdorffMomentData) (r n : ℕ) : ℝ :=
  M.moment (rootSector n) r (n / 4)

def packedTarget (M : HausdorffMomentData) (n : ℕ) : ℝ :=
  M.targetMoment (rootSector n) (n / 4)

def PackedConvergence (M : HausdorffMomentData) : Prop :=
  ∀ n : ℕ, Tendsto (fun r => packedMoment M r n) atTop (𝓝 (packedTarget M n))

theorem FOUR_GP_IFF_PACKED_CONVERGENCE (M : HausdorffMomentData) :
    FourSectorGP M ↔ PackedConvergence M := by
  constructor
  · rintro ⟨hz, ho, ha, hg⟩ n
    by_cases h0 : n % 4 = 0
    · simpa [packedMoment, packedTarget, rootSector, h0, gpTraceDataOfHausdorff]
        using hz (n / 4)
    · by_cases h1 : n % 4 = 1
      · simpa [packedMoment, packedTarget, rootSector, h0, h1,
          gpTraceDataOfHausdorff] using ho (n / 4)
      · by_cases h2 : n % 4 = 2
        · simpa [packedMoment, packedTarget, rootSector, h0, h1, h2,
            gpTraceDataOfHausdorff] using ha (n / 4)
        · simpa [packedMoment, packedTarget, rootSector, h0, h1, h2,
            gpTraceDataOfHausdorff] using hg (n / 4)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      have hm : (4*m) % 4 = 0 := by omega
      have hd : (4*m) / 4 = m := by omega
      simpa [packedMoment, packedTarget, rootSector, hm, hd,
        gpTraceDataOfHausdorff] using h (4*m)
    · intro m
      have hm : (4*m+1) % 4 = 1 := by omega
      have hd : (4*m+1) / 4 = m := by omega
      simpa [packedMoment, packedTarget, rootSector, hm, hd,
        gpTraceDataOfHausdorff] using h (4*m+1)
    · intro m
      have hm : (4*m+2) % 4 = 2 := by omega
      have hd : (4*m+2) / 4 = m := by omega
      simpa [packedMoment, packedTarget, rootSector, hm, hd,
        gpTraceDataOfHausdorff] using h (4*m+2)
    · intro m
      have hm : (4*m+3) % 4 = 3 := by omega
      have hd : (4*m+3) / 4 = m := by omega
      simpa [packedMoment, packedTarget, rootSector, hm, hd,
        gpTraceDataOfHausdorff] using h (4*m+3)

def packedHerglotzProfile (M : HausdorffMomentData) (r : ℕ) : ℂ → ℂ :=
  encodedProfile (packedMoment M r)

def packedHerglotzTarget (M : HausdorffMomentData) : ℂ → ℂ :=
  encodedProfile (packedTarget M)

def SingleInteriorHerglotzRoot (M : HausdorffMomentData) : Prop :=
  ∀ z : ℂ, 0 < z.im →
    Tendsto (fun r => packedHerglotzProfile M r z) atTop
      (𝓝 (packedHerglotzTarget M z))

theorem packedHerglotzProfile_analytic (M : HausdorffMomentData) (r : ℕ) :
    AnalyticOnNhd ℂ (packedHerglotzProfile M r) upperHalfPlane :=
  encodedProfile_analytic (packedMoment M r)

theorem packedHerglotzTarget_analytic (M : HausdorffMomentData) :
    AnalyticOnNhd ℂ (packedHerglotzTarget M) upperHalfPlane :=
  encodedProfile_analytic (packedTarget M)

theorem packedHerglotzProfile_im_nonneg
    (M : HausdorffMomentData) (r : ℕ) (z : ℂ) (hz : z ∈ upperHalfPlane) :
    0 ≤ (packedHerglotzProfile M r z).im :=
  encodedProfile_im_nonneg (packedMoment M r) z hz

theorem packedHerglotzTarget_im_nonneg
    (M : HausdorffMomentData) (z : ℂ) (hz : z ∈ upperHalfPlane) :
    0 ≤ (packedHerglotzTarget M z).im :=
  encodedProfile_im_nonneg (packedTarget M) z hz

theorem PACKED_CONVERGENCE_IFF_SINGLE_HERGLOTZ (M : HausdorffMomentData) :
    PackedConvergence M ↔ SingleInteriorHerglotzRoot M := by
  constructor
  · intro h z _hz
    exact COORDINATES_TO_ENCODED_PROFILE (packedMoment M) (packedTarget M) h z
  · intro h
    exact ENCODED_PROFILE_TO_COORDINATES (packedMoment M) (packedTarget M) h

/-- One genuine interior analytic root, equivalent to all six AHVR sectors
under the explicit arithmetic and dense-test providers. This is a faithful
re-encoding, not a proof of the retained four conjectural coordinates. -/
theorem MASTER_AHVR_IFF_SINGLE_INTERIOR_HERGLOTZ
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (hs : AffineSingularSeriesSector)
    (strip : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      SingleInteriorHerglotzRoot (globalRepairedTower U AX P) :=
  (MASTER_AHVR_IFF_FOUR_GP U AX P hs strip).trans
    ((FOUR_GP_IFF_PACKED_CONVERGENCE _).trans
      (PACKED_CONVERGENCE_IFF_SINGLE_HERGLOTZ _))

/-- The arithmetic providers are supplied by the V34 source candidates.
No zero enumeration, exact one-point enumeration, assumed sharp endpoint,
or external Herglotz interpolation object occurs in this signature. -/
theorem NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS ↔
      SingleInteriorHerglotzRoot
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) :=
  MASTER_AHVR_IFF_SINGLE_INTERIOR_HERGLOTZ U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P
    NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
    NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE

theorem NATIVE_CAYLEY_SINGLE_HERGLOTZ_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (h : SingleInteriorHerglotzRoot
      (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations
        (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) ∧
      CHALLENGERS U := by
  have ha := (NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ U P).mpr h
  exact ⟨MASTER_PACKAGE_MINIMAL_OF_AHVR U NATIVE_CAYLEY_MINIMAL_AX_INPUTS _
      (normalizedMasterAtlas U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P
        NATIVE_AFFINE_SINGULAR_SERIES_SECTOR) ha,
    MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U
      NATIVE_CAYLEY_MINIMAL_AX_INPUTS ha⟩

#print axioms MASTER_AHVR_IFF_FOUR_GP
#print axioms FOUR_GP_IFF_PACKED_CONVERGENCE
#print axioms MASTER_AHVR_IFF_SINGLE_INTERIOR_HERGLOTZ
#print axioms NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ
#print axioms NATIVE_CAYLEY_SINGLE_HERGLOTZ_MASTER_AND_CHALLENGERS

end MasterPackage.IndependentNormalizedMasterClosure
